"""Generate pure-Lean Level-5 unrestricted upper-bound theorems from exact_dual_round7_lean_targets.json.

Uses IntTree.merge chunked accumulation (deBruijn_dual_sound_of_merge) so EVERY `by decide`
stays comfortably inside Lean 4.27.0's default maxRecDepth=512 and 200k heartbeat limits.
ZERO sorry, ZERO native_decide, ZERO set_option.
"""
from __future__ import annotations

import json
import math
import pathlib
from fractions import Fraction
from typing import Dict, List, Tuple

ROOT = pathlib.Path(r"<REPO>")
SRC_JSON = ROOT / "lane3_inverse_ub" / "exact_dual_round7_lean_targets.json"
LEAN_OUT = ROOT / "lean-v5" / "Erdos" / "Proofs"


def lcm_many(xs: List[int]) -> int:
    acc = 1
    for x in xs:
        acc = math.lcm(acc, x)
    return acc


def build_tags(G: int, M: int, c0: int, j_max: int) -> Tuple[List[tuple], List[tuple]]:
    half = G // 2
    e_cells = list(range(c0, half))
    eq_tags = []
    for c in e_cells:
        for r0 in range(M):
            eq_tags.append(("flowZOut", c, r0))
            eq_tags.append(("flowZIn", c, r0))
    for c in e_cells:
        for r0 in range(M):
            for r1 in range(M):
                eq_tags.append(("flowWOut", c, r0, r1))
                eq_tags.append(("flowWIn", c, r0, r1))
    ub_tags = []
    for c in e_cells:
        ub_tags.append(("step", c))
    for c in e_cells:
        if 2 * (c + 1) <= G:
            for s in range(M):
                ub_tags.append(("j2Res", c, s))
    for c in e_cells:
        if 3 * (c + 1) <= G:
            for s in range(M):
                ub_tags.append(("j3Res", c, s))
    for j in range(2, j_max + 1):
        for c in e_cells:
            if j * (c + 1) <= G:
                ub_tags.append(("aggJ", j, c))
    return eq_tags, ub_tags


def layout_dims(G: int, M: int, c0: int):
    half = G // 2
    nEc = half - c0
    nFc = G - half
    offF = nEc * M
    offZ = offF + nFc * M
    offW = offZ + nEc * M * M
    nv = offW + nEc * M * M * M
    depth = 0
    while (1 << depth) < nv:
        depth += 1
    return half, nEc, nFc, offF, offZ, offW, nv, depth


def min_step(r0: int, r1: int, M: int) -> int:
    return (r1 + M - r0 % M - 1) % M + 1


def py_row_terms(G: int, M: int, c0: int, tag: tuple) -> List[Tuple[int, int]]:
    half, nEc, nFc, offF, offZ, offW, nv, _ = layout_dims(G, M, c0)
    ie = lambda c, r: (c - c0) * M + r
    if_ = lambda c, s: offF + (c - half) * M + s
    iz = lambda c, r0, r1: offZ + ((c - c0) * M + r0) * M + r1
    iw = lambda c, r0, r1, r2: offW + (((c - c0) * M + r0) * M + r1) * M + r2
    kind = tag[0]
    if kind == "flowZOut":
        _, c, r0 = tag
        return [(ie(c, r0), -1)] + [(iz(c, r0, r1), 1) for r1 in range(M)]
    if kind == "flowZIn":
        _, c, r1 = tag
        return [(ie(c, r1), -1)] + [(iz(c, r0, r1), 1) for r0 in range(M)]
    if kind == "flowWOut":
        _, c, r0, r1 = tag
        return [(iz(c, r0, r1), -1)] + [(iw(c, r0, r1, r2), 1) for r2 in range(M)]
    if kind == "flowWIn":
        _, c, r1, r2 = tag
        return [(iz(c, r1, r2), -1)] + [(iw(c, r0, r1, r2), 1) for r0 in range(M)]
    if kind == "step":
        _, c = tag
        return [(iz(c, r0, r1), min_step(r0, r1, M)) for r0 in range(M) for r1 in range(M)]
    if kind == "j2Res":
        _, c, s = tag
        out = [(iz(c, r0, (s + M - r0) % M), 1) for r0 in range(M)]
        for dt in range(2):
            t = 2 * c + dt
            if t < half:
                if c0 <= t:
                    out.append((ie(t, s), 1))
            else:
                out.append((if_(t, s), -1))
        return out
    if kind == "j3Res":
        _, c, s = tag
        out = [(iw(c, r0, r1, (s + 2 * M - r0 - r1) % M), 1) for r0 in range(M) for r1 in range(M)]
        for dt in range(3):
            t = 3 * c + dt
            if t < half:
                if c0 <= t:
                    out.append((ie(t, s), 1))
            else:
                out.append((if_(t, s), -1))
        return out
    if kind == "aggJ":
        _, j, c = tag
        out = [(ie(c, r), 1) for r in range(M)]
        for dt in range(j):
            t = j * c + dt
            if t < half:
                if c0 <= t:
                    out.extend((ie(t, r), 1) for r in range(M))
            else:
                out.extend((if_(t, s), -1) for s in range(M))
        return out
    if kind == "varUb":
        return [(tag[1], 1)]
    raise ValueError(tag)


def py_rhs(G: int, M: int, c0: int, tag: tuple) -> Tuple[int, int]:
    half = G // 2
    kind = tag[0]
    if kind in ("flowZOut", "flowZIn", "flowWOut", "flowWIn"):
        return 0, 1
    if kind == "step":
        return M, 1
    if kind == "j2Res":
        cl = sum(1 for dt in range(2) if 2 * tag[1] + dt < half)
        return cl, 2 * cl
    if kind == "j3Res":
        cl = sum(1 for dt in range(3) if 3 * tag[1] + dt < half)
        return cl, 2 * cl
    if kind == "aggJ":
        cl = sum(1 for dt in range(tag[1]) if tag[1] * tag[2] + dt < half)
        return cl * M, cl + (tag[1] - 1)
    if kind == "varUb":
        return 1, 2
    raise ValueError(tag)


def fmt_tag(tag: tuple) -> str:
    k = tag[0]
    if k == "flowZOut":
        return f".flowZOut {tag[1]} {tag[2]}"
    if k == "flowZIn":
        return f".flowZIn {tag[1]} {tag[2]}"
    if k == "flowWOut":
        return f".flowWOut {tag[1]} {tag[2]} {tag[3]}"
    if k == "flowWIn":
        return f".flowWIn {tag[1]} {tag[2]} {tag[3]}"
    if k == "step":
        return f".step {tag[1]}"
    if k == "j2Res":
        return f".j2Res {tag[1]} {tag[2]}"
    if k == "j3Res":
        return f".j3Res {tag[1]} {tag[2]}"
    if k == "aggJ":
        return f".aggJ {tag[1]} {tag[2]}"
    if k == "varUb":
        return f".varUb {tag[1]}"
    raise ValueError(tag)


def dict_to_tree(d: Dict[int, int], depth: int, base: int = 0) -> str:
    if not d:
        return ".empty"
    if depth == 0:
        return f".leaf ({d.get(base, 0)} : Int)"
    half = 1 << (depth - 1)
    left = {k: v for k, v in d.items() if k < base + half}
    right = {k: v for k, v in d.items() if k >= base + half}
    ls = dict_to_tree(left, depth - 1, base)
    rs = dict_to_tree(right, depth - 1, base + half)
    if ls == ".empty" and rs == ".empty":
        return ".empty"
    return f".node ({ls}) ({rs})"


def convert_cert(cert: dict):
    G, M = cert["G"], cert["M"]
    u_min = Fraction(cert["u_min"])
    assert (u_min * G).denominator == 1, f"{cert['label']}: non-integer c0"
    c0 = int(u_min * G)
    j_max = cert["kw"]["j_max"]
    eq_tags, ub_tags = build_tags(G, M, c0, j_max)
    assert len(eq_tags) == cert["n_eq"]
    assert len(ub_tags) == cert["n_ub"]

    scaled_fracs = []
    rows_frac: List[Tuple[tuple, Fraction]] = []
    for idx, val_s in cert["y_eq_sparse"]:
        v = Fraction(val_s) * G
        scaled_fracs.append(v)
        rows_frac.append((eq_tags[idx], v))
    for idx, val_s in cert["y_ub_sparse"]:
        v = Fraction(val_s) * G
        assert v >= 0
        scaled_fracs.append(v)
        rows_frac.append((ub_tags[idx], v))
    for idx, val_s in cert["w_ub_sparse"]:
        v = Fraction(val_s) * G
        assert v >= 0
        scaled_fracs.append(v)
        rows_frac.append((("varUb", idx), v))

    D = lcm_many([f.denominator for f in scaled_fracs])
    rows = [(tag, int(v * D)) for tag, v in rows_frac]

    half, nEc, nFc, offF, offZ, offW, nv, depth = layout_dims(G, M, c0)
    acc = [0] * nv
    for dc in range(nEc):
        for r in range(M):
            acc[dc * M + r] -= D
    for dc in range(nFc):
        for s in range(M):
            acc[offF + dc * M + s] += D
    rhs_main = 0
    rhs_err = 0
    for tag, y in rows:
        is_flow = tag[0] in ("flowZOut", "flowZIn", "flowWOut", "flowWIn")
        if not is_flow:
            assert y >= 0
        for k, a in py_row_terms(G, M, c0, tag):
            acc[k] += y * a
        rm, re = py_rhs(G, M, c0, tag)
        if is_flow:
            if y < 0:
                rhs_err += (-y)
        else:
            rhs_main += y * rm
            rhs_err += y * re

    min_acc = min(acc)
    assert min_acc >= 0, f"{cert['label']}: negative dual slack {min_acc}"
    ub = Fraction(cert["exact_rational_ub"])
    numB, denB = ub.numerator, ub.denominator
    assert D * denB * G * M + 2 * denB * rhs_main <= 2 * numB * D * G * M
    cErr = (D + rhs_err + D - 1) // D
    assert D + rhs_err <= D * cErr
    return {
        "label": cert["label"],
        "G": G, "M": M, "c0": c0, "half": half, "depth": depth, "nv": nv,
        "D": D, "numB": numB, "denB": denB, "cErr": cErr, "u_min": u_min,
        "rows": rows, "rhs_main": rhs_main, "rhs_err": rhs_err, "acc": acc,
    }


def bmerge_expr(names: List[str]) -> str:
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"IntTree.merge ({bmerge_expr(names[:mid])}) ({bmerge_expr(names[mid:])})"


def emit_module(mod_name: str, ns_name: str, info: dict, extra_thms: str = ""):
    G, M, c0, half, depth, D = info["G"], info["M"], info["c0"], info["half"], info["depth"], info["D"]
    nEc, nFc = half - c0, G - half
    offF = nEc * M

    # Split objNegTerms and certRows into small chunks so EVERY `by decide` stays well under maxRecDepth=512.
    # For row chunks, aim for <= 35 pairs per chunk.
    obj_terms: List[Tuple[int, int]] = []
    for dc in range(nEc):
        for r in range(M):
            obj_terms.append((dc * M + r, -D))
    for dc in range(nFc):
        for s in range(M):
            obj_terms.append((offF + dc * M + s, D))

    # Build objective chunks by slicing range(nEc) and range(nFc) so `objPairs_eq` uses `List.range'_append` + `decide`.
    step = max(1, 36 // M)
    obj_groups: List[Tuple[str, int, int, List[Tuple[int, int]]]] = []
    ec_chunks: List[Tuple[int, int, List[Tuple[int, int]]]] = []
    for lo in range(0, nEc, step):
        ln = min(step, nEc - lo)
        ps = [((lo + d) * M + r, -D) for d in range(ln) for r in range(M)]
        obj_groups.append(("ec", lo, ln, ps))
        ec_chunks.append((lo, ln, ps))
    fc_chunks: List[Tuple[int, int, List[Tuple[int, int]]]] = []
    for lo in range(0, nFc, step):
        ln = min(step, nFc - lo)
        ps = [(offF + (lo + d) * M + s, D) for d in range(ln) for s in range(M)]
        obj_groups.append(("fc", lo, ln, ps))
        fc_chunks.append((lo, ln, ps))
    obj_terms: List[Tuple[int, int]] = [p for _, _, _, ps in obj_groups for p in ps]

    # Build row groups (<= 36 pairs per chunk)
    rows = info["rows"]
    row_groups: List[List[Tuple[tuple, int]]] = []
    cur_grp: List[Tuple[tuple, int]] = []
    cur_len = 0
    for tag, y in rows:
        tlen = len(py_row_terms(G, M, c0, tag))
        if cur_grp and cur_len + tlen > 36:
            row_groups.append(cur_grp)
            cur_grp = []
            cur_len = 0
        cur_grp.append((tag, y))
        cur_len += tlen
    if cur_grp:
        row_groups.append(cur_grp)

    # Verify sum
    tot_dict: Dict[int, int] = {}
    for k, v in obj_terms:
        tot_dict[k] = tot_dict.get(k, 0) + v
    for grp in row_groups:
        for tag, y in grp:
            for k, a in py_row_terms(G, M, c0, tag):
                tot_dict[k] = tot_dict.get(k, 0) + y * a
    tot_dict = {k: v for k, v in tot_dict.items() if v != 0}
    for k, v in tot_dict.items():
        assert v == info["acc"][k] and v >= 0

    un, ud = info["u_min"].numerator, info["u_min"].denominator
    # Build literal slack tree `tTot`
    tTot_expr = dict_to_tree(tot_dict, depth)

    # Build pair-list chunks in exact order matching `objNegTerms` + `scaledContribs`
    lines = [
        "import Mathlib.Data.Real.Basic",
        "import Erdos.Proofs.IntervalDefs",
        "import Erdos.Proofs.UpperBoundDeBruijn",
        "",
        f"/-! # Level-5 Unrestricted Upper Bound: `{info['label']}`",
        f"    `∀ N, ∀ A ⊆ Icc (({un} * N) / {ud} + 1) N, ConsecutiveSumFree A →`",
        f"      `(A.card : ℝ) ≤ ({info['numB']} / {info['denB']} : ℝ) * (N : ℝ) + {info['cErr']}`",
        f"    `G={G}, M={M}, c0={c0}, nv={info['nv']}, D={D}, rows={len(rows)}, nonzero_slack={len(tot_dict)}`.",
        "    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/",
        "",
        f"namespace {ns_name}",
        "",
        "open Erdos867V2 Erdos867DeBruijn",
        "",
        f"def layout : LPLayout := {{ G := {G}, M := {M}, c0 := {c0}, half := {half}, depth := {depth} }}",
        "",
    ]

    # Emit objective & row chunks, computing each chunk's IntTree as a literal via `decide`!
    tree_names: List[str] = []
    tree_dicts: List[Dict[int, int]] = []
    pair_defs: List[str] = []
    chunk_eqs: List[str] = []

    for gi, (kind, lo, ln, ogrp) in enumerate(obj_groups):
        d_i: Dict[int, int] = {}
        for k, v in ogrp:
            d_i[k] = d_i.get(k, 0) + v
        ps_s = ", ".join(f"({k}, ({v} : Int))" for k, v in ogrp)
        lines.append(f"private def op_{gi} : List (Nat × Int) := [{ps_s}]")
        lines.append(f"private def ot_{gi} : IntTree := {dict_to_tree(d_i, depth)}")
        lines.append(f"private theorem ot_{gi}_eq : IntTree.addList {depth} .empty op_{gi} = ot_{gi} := by decide")
        lines.append(f"private theorem ot_{gi}_wf : ot_{gi}.wf {depth} := by rw [← ot_{gi}_eq]; exact IntTree.wf_addList {depth} op_{gi} .empty (IntTree.wf_empty {depth})")
        lines.append(f"private theorem op_{gi}_lt : ∀ p ∈ op_{gi}, p.1 < 1 <<< {depth} := fun p hp => of_decide_eq_true (List.all_eq_true.mp (show op_{gi}.all (fun q => decide (q.1 < 1 <<< {depth})) = true by decide) p hp)")
        if kind == "ec":
            lines.append(f"private theorem op_{gi}_src : (List.range' {lo} {ln}).flatMap (fun dc => (List.range {M}).map (fun r => (layout.ie (layout.c0 + dc) r, -({D} : Int)))) = op_{gi} := by decide")
        else:
            lines.append(f"private theorem op_{gi}_src : (List.range' {lo} {ln}).flatMap (fun dc => (List.range {M}).map (fun s => (layout.if_ (layout.half + dc) s, ({D} : Int)))) = op_{gi} := by decide")
        tree_names.append(f"ot_{gi}")
        tree_dicts.append(d_i)
        pair_defs.append(f"op_{gi}")
        chunk_eqs.append(f"(ot_{gi}, op_{gi})")

    # Emit row groups with explicit `rg_i`, `rt_i`, `hrg_i`, `rm_i`, `re_i`!
    rg_names: List[str] = []
    for ri, rgrp in enumerate(row_groups):
        d_i: Dict[int, int] = {}
        rm_i = 0
        re_i = 0
        for tag, y in rgrp:
            for k, a in py_row_terms(G, M, c0, tag):
                d_i[k] = d_i.get(k, 0) + y * a
            m_t, e_t = py_rhs(G, M, c0, tag)
            if tag[0] in ("flowZOut", "flowZIn", "flowWOut", "flowWIn"):
                if y < 0:
                    re_i += -y
            else:
                rm_i += y * m_t
                re_i += y * e_t
        rs_s = ", ".join(f"({fmt_tag(t)}, ({y} : Int))" for t, y in rgrp)
        lines.append(f"private def rg_{ri} : List (CTag × Int) := [{rs_s}]")
        lines.append(f"private def rt_{ri} : IntTree := {dict_to_tree(d_i, depth)}")
        lines.append(f"private theorem rt_{ri}_eq : IntTree.addList {depth} .empty (scaledContribs layout rg_{ri}) = rt_{ri} := by decide")
        lines.append(f"private theorem rt_{ri}_wf : rt_{ri}.wf {depth} := by rw [← rt_{ri}_eq]; exact IntTree.wf_addList {depth} (scaledContribs layout rg_{ri}) .empty (IntTree.wf_empty {depth})")
        lines.append(f"private theorem rg_{ri}_lt : ∀ p ∈ scaledContribs layout rg_{ri}, p.1 < 1 <<< {depth} := fun p hp => of_decide_eq_true (List.all_eq_true.mp (show (scaledContribs layout rg_{ri}).all (fun q => decide (q.1 < 1 <<< {depth})) = true by decide) p hp)")
        lines.append(f"private theorem hrg_{ri} : rg_{ri}.all (fun (tag, y) => validTag layout tag && (isFlowTag tag || decide (0 ≤ y))) = true := by decide")
        lines.append(f"private theorem rm_{ri} : certRhsMain layout rg_{ri} = {rm_i} := by decide")
        lines.append(f"private theorem re_{ri} : certRhsErr layout rg_{ri} = {re_i} := by decide")
        tree_names.append(f"rt_{ri}")
        tree_dicts.append(d_i)
        rg_names.append(f"rg_{ri}")

    # Balanced binary trees separately for objective chunks (`obj`) and row chunks (`row`),
    # so EVERY proof step (ev, src, hrows, rm, re) has depth O(log n) — NEVER hits maxRecDepth!
    lines.append("")
    lines.append("private theorem range'_split (a b c : Nat) : List.range' a (b + c) = List.range' a b ++ List.range' (a + b) c := by rw [← List.range'_append_1]")

    def emit_obj_tree(idxs: List[int], pfx: str, is_ec: bool) -> Tuple[str, str, str, Dict[int, int], int, int]:
        if len(idxs) == 1:
            gi = idxs[0]
            _, lo, ln, _ = obj_groups[gi]
            d_i = tree_dicts[gi]
            return f"ot_{gi}", f"op_{gi}", f"ev_ot_{gi}", d_i, lo, ln
        mid = len(idxs) // 2
        lt, lp, le, ld, llo, lln = emit_obj_tree(idxs[:mid], pfx + "L", is_ec)
        rt, rp, re, rd, rlo, rln = emit_obj_tree(idxs[mid:], pfx + "R", is_ec)
        assert llo + lln == rlo
        md = dict(ld)
        for k, v in rd.items():
            md[k] = md.get(k, 0) + v
        tn = f"bmo_{pfx}"
        pn = f"po_{pfx}"
        lines.append(f"private def {pn} : List (Nat × Int) := {lp} ++ {rp}")
        lines.append(f"private def {tn} : IntTree := {dict_to_tree(md, depth)}")
        lines.append(f"private theorem {tn}_eq : IntTree.merge {lt} {rt} = {tn} := by decide")
        lines.append(f"private theorem {tn}_wf : {tn}.wf {depth} := by rw [← {tn}_eq]; exact IntTree.wf_merge {depth} {lt} {rt} {lt}_wf {rt}_wf")
        fn = ("fun dc => (List.range " + str(M) + ").map (fun r => (layout.ie (layout.c0 + dc) r, -(" + str(D) + " : Int)))"
              if is_ec else
              "fun dc => (List.range " + str(M) + ").map (fun s => (layout.if_ (layout.half + dc) s, (" + str(D) + " : Int)))")
        lines.append(f"private theorem {pn}_src : (List.range' {llo} {lln + rln}).flatMap ({fn}) = {pn} := by rw [show {lln + rln} = {lln} + {rln} from rfl, range'_split, List.flatMap_append, {lp}_src, {rp}_src]; rfl")
        lines.append(f"private theorem ev_{tn} (N : Nat) (A : Finset Nat) : {tn}.evalSum (layout.evalVar N A) {depth} 0 = ({pn}.map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← {tn}_eq, IntTree.evalSum_merge {depth} 0 {lt} {rt} {lt}_wf {rt}_wf, {le} N A, {re} N A]; simp only [{pn}, List.map_append, List.sum_append]")
        return tn, pn, f"ev_{tn}", md, llo, lln + rln

    for gi in range(len(obj_groups)):
        lines.append(f"private theorem ev_ot_{gi} (N : Nat) (A : Finset Nat) : ot_{gi}.evalSum (layout.evalVar N A) {depth} 0 = (op_{gi}.map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← ot_{gi}_eq, IntTree.evalSum_addList {depth} op_{gi} .empty (IntTree.wf_empty {depth}) op_{gi}_lt]; simp [IntTree.evalSum]")

    ec_idxs = [i for i, g in enumerate(obj_groups) if g[0] == "ec"]
    fc_idxs = [i for i, g in enumerate(obj_groups) if g[0] == "fc"]
    ec_t, ec_p, ec_ev, ec_d, ec_lo, ec_ln = emit_obj_tree(ec_idxs, "E", True)
    fc_t, fc_p, fc_ev, fc_d, fc_lo, fc_ln = emit_obj_tree(fc_idxs, "F", False)
    assert ec_lo == 0 and ec_ln == nEc and fc_lo == 0 and fc_ln == nFc
    obj_d = dict(ec_d)
    for k, v in fc_d.items():
        obj_d[k] = obj_d.get(k, 0) + v
    lines.append(f"private def objPairs : List (Nat × Int) := {ec_p} ++ {fc_p}")
    lines.append(f"private def bm_obj : IntTree := {dict_to_tree(obj_d, depth)}")
    lines.append(f"private theorem bm_obj_eq : IntTree.merge {ec_t} {fc_t} = bm_obj := by decide")
    lines.append(f"private theorem bm_obj_wf : bm_obj.wf {depth} := by rw [← bm_obj_eq]; exact IntTree.wf_merge {depth} {ec_t} {fc_t} {ec_t}_wf {fc_t}_wf")
    lines.append(f"private theorem ev_bm_obj (N : Nat) (A : Finset Nat) : bm_obj.evalSum (layout.evalVar N A) {depth} 0 = (objPairs.map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← bm_obj_eq, IntTree.evalSum_merge {depth} 0 {ec_t} {fc_t} {ec_t}_wf {fc_t}_wf, {ec_ev} N A, {fc_ev} N A]; simp only [objPairs, List.map_append, List.sum_append]")
    lines.append(f"private theorem objPairs_eq : objNegTerms layout {D} = objPairs := by")
    lines.append(f"  change ((List.range {nEc}).flatMap fun dc => (List.range {M}).map fun r => (layout.ie (layout.c0 + dc) r, -({D} : Int))) ++")
    lines.append(f"         ((List.range {nFc}).flatMap fun dc => (List.range {M}).map fun s => (layout.if_ (layout.half + dc) s, ({D} : Int))) = objPairs")
    lines.append(f"  rw [show List.range {nEc} = List.range' 0 {nEc} from List.range_eq_range', show List.range {nFc} = List.range' 0 {nFc} from List.range_eq_range', {ec_p}_src, {fc_p}_src]; rfl")
    lines.append("")

    # Emit balanced row trees carrying `rt`, `rg`, `hrg`, `rm`, `re`, and `ev`!
    row_base = len(obj_groups)
    row_rm_vals: List[int] = []
    row_re_vals: List[int] = []
    for ri, rgrp in enumerate(row_groups):
        rm_i, re_i = 0, 0
        for tag, y in rgrp:
            m_t, e_t = py_rhs(G, M, c0, tag)
            if tag[0] in ("flowZOut", "flowZIn", "flowWOut", "flowWIn"):
                if y < 0:
                    re_i += -y
            else:
                rm_i += y * m_t
                re_i += y * e_t
        row_rm_vals.append(rm_i)
        row_re_vals.append(re_i)
        lines.append(f"private theorem ev_rt_{ri} (N : Nat) (A : Finset Nat) : rt_{ri}.evalSum (layout.evalVar N A) {depth} 0 = ((scaledContribs layout rg_{ri}).map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← rt_{ri}_eq, IntTree.evalSum_addList {depth} (scaledContribs layout rg_{ri}) .empty (IntTree.wf_empty {depth}) rg_{ri}_lt]; simp [IntTree.evalSum]")

    def emit_row_tree(idxs: List[int], pfx: str) -> Tuple[str, str, str, str, str, str, Dict[int, int], int, int]:
        if len(idxs) == 1:
            ri = idxs[0]
            return f"rt_{ri}", f"rg_{ri}", f"ev_rt_{ri}", f"hrg_{ri}", f"rm_{ri}", f"re_{ri}", tree_dicts[row_base + ri], row_rm_vals[ri], row_re_vals[ri]
        mid = len(idxs) // 2
        lt, lg, le, lh, lm, lre, ld, lm_v, lre_v = emit_row_tree(idxs[:mid], pfx + "L")
        rt, rg, re, rh, rm, rre, rd, rm_v, rre_v = emit_row_tree(idxs[mid:], pfx + "R")
        md = dict(ld)
        for k, v in rd.items():
            md[k] = md.get(k, 0) + v
        tn, gn = f"bmr_{pfx}", f"gr_{pfx}"
        mv, rev = lm_v + rm_v, lre_v + rre_v
        lines.append(f"private def {gn} : List (CTag × Int) := {lg} ++ {rg}")
        lines.append(f"private def {tn} : IntTree := {dict_to_tree(md, depth)}")
        lines.append(f"private theorem {tn}_eq : IntTree.merge {lt} {rt} = {tn} := by decide")
        lines.append(f"private theorem {tn}_wf : {tn}.wf {depth} := by rw [← {tn}_eq]; exact IntTree.wf_merge {depth} {lt} {rt} {lt}_wf {rt}_wf")
        lines.append(f"private theorem h{gn} : {gn}.all (fun (tag, y) => validTag layout tag && (isFlowTag tag || decide (0 ≤ y))) = true := by rw [{gn}, List.all_append, {lh}, {rh}]; rfl")
        lines.append(f"private theorem m{gn} : certRhsMain layout {gn} = {mv} := by rw [{gn}, certRhsMain_append, {lm}, {rm}]")
        lines.append(f"private theorem e{gn} : certRhsErr layout {gn} = {rev} := by rw [{gn}, certRhsErr_append, {lre}, {rre}]")
        lines.append(f"private theorem ev_{tn} (N : Nat) (A : Finset Nat) : {tn}.evalSum (layout.evalVar N A) {depth} 0 = ((scaledContribs layout {gn}).map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← {tn}_eq, IntTree.evalSum_merge {depth} 0 {lt} {rt} {lt}_wf {rt}_wf, {le} N A, {re} N A]; simp only [{gn}, scaledContribs, List.flatMap_append, List.map_append, List.sum_append]")
        return tn, gn, f"ev_{tn}", f"h{gn}", f"m{gn}", f"e{gn}", md, mv, rev

    rw_t, rw_g, rw_ev, rw_h, rw_m, rw_e, rw_d, _, _ = emit_row_tree(list(range(len(row_groups))), "W")
    root_d = dict(obj_d)
    for k, v in rw_d.items():
        root_d[k] = root_d.get(k, 0) + v
    lines.append(f"def certRows : List (CTag × Int) := {rw_g}")
    lines.append(f"private def bm_root : IntTree := {dict_to_tree(root_d, depth)}")
    lines.append(f"private theorem bm_root_eq : IntTree.merge bm_obj {rw_t} = bm_root := by decide")
    lines.append(f"private theorem bm_root_wf : bm_root.wf {depth} := by rw [← bm_root_eq]; exact IntTree.wf_merge {depth} bm_obj {rw_t} bm_obj_wf {rw_t}_wf")
    lines.append(f"private theorem root_nn : bm_root.allNonneg = true := by decide")
    lines.append(f"private theorem ev_bm_root (N : Nat) (A : Finset Nat) : bm_root.evalSum (layout.evalVar N A) {depth} 0 = (objPairs.map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum + ((scaledContribs layout certRows).map (fun p => (p.2 : ℝ) * layout.evalVar N A p.1)).sum := by rw [← bm_root_eq, IntTree.evalSum_merge {depth} 0 bm_obj {rw_t} bm_obj_wf {rw_t}_wf, ev_bm_obj N A, {rw_ev} N A]; rfl")

    numB, denB, cErr = info["numB"], info["denB"], info["cErr"]
    lhs_m = D * info["denB"] * G * M + 2 * info["denB"] * info["rhs_main"]
    rhs_m = 2 * numB * D * G * M
    lhs_e = D + info["rhs_err"]
    rhs_e = D * cErr
    m_tac = "; decide"
    e_tac = "" if lhs_e == rhs_e else "; decide"
    lines.extend([
        "",
        "private theorem hrows_ok : ∀ x ∈ certRows, validTag layout x.1 = true ∧ (isFlowTag x.1 = true ∨ 0 ≤ x.2) := by",
        "  intro x hx",
        f"  have := List.all_eq_true.mp {rw_h} x hx",
        "  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this",
        "",
        f"private theorem hmain_ok : {D} * {denB} * layout.G * layout.M + 2 * {denB} * certRhsMain layout certRows ≤ 2 * {numB} * {D} * layout.G * layout.M := by",
        f"  rw [show certRows = {rw_g} from rfl, {rw_m}]{m_tac}",
        f"private theorem herr_ok : {D} + certRhsErr layout certRows ≤ {D} * {cErr} := by",
        f"  rw [show certRows = {rw_g} from rfl, {rw_e}]{e_tac}",
        "",
        "theorem upper_bound (N : Nat) (A : Finset Nat)",
        f"    (hsub : A ⊆ Finset.Icc ({c0} * N / {G} + 1) N)",
        "    (hcsf : ConsecutiveSumFree A) :",
        f"    (A.card : ℝ) ≤ ({numB} : ℝ) / ({denB} : ℝ) * (N : ℝ) + ({cErr} : ℝ) := by",
        f"  exact deBruijn_dual_sound_of_merge (L := layout) (D := {D}) (numB := {numB}) (denB := {denB}) (cErr := {cErr})",
        "    (rows := certRows) (ts := [bm_root]) (tTot := bm_root)",
        "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
        "    hrows_ok",
        "    (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact bm_root_wf)",
        "    rfl",
        "    root_nn",
        "    (fun {N' A'} => by simp only [List.map_singleton, List.sum_singleton, objPairs_eq]; exact ev_bm_root N' A')",
        "    hmain_ok herr_ok hsub hcsf",
        extra_thms,
        f"end {ns_name}",
        "",
    ])
    path = LEAN_OUT / f"{mod_name}.lean"
    path.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {path.name}: {info['label']} -> {numB}/{denB} + {cErr} ({len(obj_groups)} obj + {len(row_groups)} row chunks, {len(tot_dict)} slack leaves)")


def main():
    data = json.loads(SRC_JSON.read_text(encoding="utf-8"))
    by_label = {c["label"]: c for c in data["certificates"]}
    for mod_name, ns_name, label, extra in [
        ("UpperBoundU16Compact", "Erdos867UpperU16", "u16_M2_G36_j23",
         "\ntheorem strictly_below_3_5 : (167 : ℚ) / 288 < 3 / 5 := by norm_num\n"),
        ("UpperBoundU15", "Erdos867UpperU15", "u15_M6_G40_j23",
         "\ntheorem strictly_below_11_20 : (263 : ℚ) / 480 < 11 / 20 := by norm_num\n"),
        ("UpperBoundU18Compact", "Erdos867UpperU18", "u18_M6_G48_j23",
         "\ntheorem strictly_below_39_64 : (1403 : ℚ) / 2304 < 39 / 64 := by norm_num\n"),
    ]:
        info = convert_cert(by_label[label])
        emit_module(mod_name, ns_name, info, extra)


if __name__ == "__main__":
    main()
