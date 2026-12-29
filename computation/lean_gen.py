"""Erdos #867 - generate the Lean module that proves "density delta" for ONE residue table.

The generic theory (greedy lemma, pure windows, defect-pair count, the counting theorem and the final assembly) is
proved once, for an arbitrary table, in `lean/Erdos/Proofs/P0867Gen.lean` (namespace `Erdos867Gen`, structure
`Params`, theorem `density`).  What a TABLE module has to supply is only data and finite checks, and this script
writes exactly that from a table JSON (`data/construction_G*_Q*.json`, the format `certificate.py` reads):

  * `Etab`      the residue table as a band function ℕ → List ℕ                         (data)
  * `Etab_lt`   all residues are < Q                                                    (decide +kernel)
  * `C1_chunk*` the whole-table consistency check (C1), in chunks of emitter cells      (decide +kernel)
  * `tbl`       the `Erdos867Gen.Params` instance (grid inequalities by norm_num/decide)
  * `FcntB_*`   |F_k| for one k of every maximal block of top cells with equal E_(k/j)   (decide +kernel)
  * `sum_E`, `sum_FcntB`   S1 = sum |E_c| and S2 = sum_{k>=H} |F_k|
  * the final theorem `erdos867_density_<num>_<den>` from `Erdos867Gen.density`.

Before writing anything the script recomputes everything in exact integer arithmetic (an independent Python mirror of
the Lean definitions `nextD`/`firstSum`/`Tset`/`pF`/`C1Prop`), checks the grid inequalities the Lean structure needs,
and cross-checks the density against `certificate.py` (so a wrong table or a mirror bug aborts here, not in Lean).

Grid assumptions (the `Params` fields): G = 2H cells, emitter cells c0 <= c < H, top cells H <= k < 2H,
J = max{j : j c0 < G} (so 2H <= (J+1) c0), L = least with H <= (2+L) c0, P = lcm(Q, 2Q, ..., JQ), Q | P.
Any table JSON on such a grid works; nothing else is hard-coded.

Usage (from the repo root or anywhere):
    py problems/0867/lean_gen.py problems/0867/data/construction_G120_Q72_c15c.json \
        --module P0867Q72 --namespace Erdos867Q72 --out lean/Erdos/Proofs/P0867Q72.lean
Then add `import Erdos.Proofs.P0867Q72` to lean/Erdos.lean and build ONLY that module through the gate:
    cd lean && py <NIGHT>/gate.py --timeout 1800 -- lake build Erdos.Proofs.P0867Q72

With `--emit-839` it also writes the Erdos #839 instance module (default name: `<module>` with `P0867` replaced by
`P0839`, e.g. `P0839Q72`): the infinite sum-of-consecutive-free sequence of upper density `delta`, from the table-generic
`Erdos839Gen.erdos839_gen` (`lean/Erdos/Proofs/P0839Gen.lean`).  It imports `Erdos.Proofs.P0839Gen` and the main 867 module.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


# ---------------------------------------------------------------- Python mirror of the Lean definitions

def next_d(Q: int, Es: frozenset, a: int) -> int:
    """least y >= a with y % Q in Es (Lean: nextD, fuel Q)"""
    for y in range(a, a + Q):
        if y % Q in Es:
            return y
    raise ValueError("empty residue set")


def first_sum(Q: int, Es: frozenset, a: int, j: int) -> int:
    tot = 0
    for _ in range(j):
        x = next_d(Q, Es, a)
        tot += x
        a = x + 1
    return tot


def tset(Q: int, E: list[int], j: int) -> list[int]:
    """Lean: Tset Q E j = (List.range Q).map (fun a => firstSum Q E a j % (j*Q))"""
    Es = frozenset(E)
    return [first_sum(Q, Es, a, j) % (j * Q) for a in range(Q)]


class Table:
    def __init__(self, path: Path):
        d = json.loads(path.read_text())
        self.path = path
        self.sha = hashlib.sha256(path.read_bytes()).hexdigest()[:16]
        self.G, self.Q, self.c0 = d["G"], d["Q"], d["c0"]
        assert self.G % 2 == 0, "G must be even (top half = cells G/2 .. G-1)"
        self.H = self.G // 2
        self.E = {}
        for a, b, res in d["bands"]:
            assert 0 <= a <= b < self.H and all(0 <= r < self.Q for r in res)
            for c in range(a, b + 1):
                assert c not in self.E, "overlapping bands"
                self.E[c] = sorted(set(res))
        assert sorted(self.E) == list(range(self.c0, self.H)), "bands must cover c0..H-1 exactly once"
        self.J = max(j for j in range(2, self.G + 1) if j * self.c0 < self.G)
        assert 2 * self.H <= (self.J + 1) * self.c0
        assert self.c0 >= 1
        P = self.Q
        for j in range(2, self.J + 1):
            P = lcm(P, j * self.Q)
        self.P = P
        self.m = P // self.Q
        assert self.P == self.Q * self.m
        self.L = next(L for L in range(0, 100) if self.H <= (2 + L) * self.c0)

    def Ec(self, c: int) -> list[int]:
        """the Lean band function Etab: [] outside [c0, H)"""
        return self.E.get(c, [])

    def tuple_at(self, k: int):
        return tuple(tuple(self.Ec(k // j)) for j in range(2, self.J + 1))


def check_c1(t: Table) -> int:
    """Mirror of C1Prop over all emitter cells; returns the number of (c, j, receiver k) triples examined."""
    n = 0
    for c in range(t.c0, t.H):
        if not t.Ec(c):
            continue
        for j in range(2, t.J + 1):
            ts = set(x % t.Q for x in tset(t.Q, t.Ec(c), j))
            for k in range(j * c, j * c + j):
                if t.c0 <= k < t.H and t.Ec(k):
                    bad = ts & set(t.Ec(k))
                    assert not bad, f"C1 fails at c={c} j={j} k={k}: {sorted(bad)}"
                    n += 1
    return n


def fset(t: Table, k: int) -> bytearray:
    """membership array of F_k inside [0, P): mirror of Lean pF/pB"""
    ys = bytearray(t.P)
    for j in range(2, t.J + 1):
        E = t.Ec(k // j)
        if not E:
            continue
        T = set(tset(t.Q, E, j))
        mod = j * t.Q
        for y in range(t.P):
            if y % mod in T:
                ys[y] = 1
    return ys


def fcnt(t: Table, k: int) -> int:
    """|F_k|"""
    return sum(fset(t, k))


def term_data(t: Table, k: int) -> list[tuple[int, int]]:
    """the (modulus, mask) pairs of Lean `jm k j`, j = 2..J: modulus j Q, mask = bit set of T_j(E_(k/j)) (0 if E empty)"""
    out = []
    for j in range(2, t.J + 1):
        E = t.Ec(k // j)
        m = 0
        if E:
            for x in tset(t.Q, E, j):
                m |= 1 << x
        out.append((j * t.Q, m))
    return out


def y_splits(P: int, ychunk: int) -> list[int]:
    """split points 0 = a_0 < a_1 < ... < a_r = P with every slice <= ychunk"""
    r = max(1, -(-P // ychunk))
    s = -(-P // r)
    pts = [min(i * s, P) for i in range(r)] + [P]
    return pts


def blocks_of_top(t: Table, ychunk: int):
    """maximal runs [lo, hi) of top cells with identical (E_(k/j))_(j=2..J); returns (lo, hi, |F_lo|, slice counts)"""
    out = []
    k = t.H
    while k < 2 * t.H:
        lo = k
        tup = t.tuple_at(k)
        while k < 2 * t.H and t.tuple_at(k) == tup:
            k += 1
        out.append((lo, k))
    res = []
    cache = {}
    pts = y_splits(t.P, ychunk)
    for lo, hi in out:
        tup = t.tuple_at(lo)
        if tup not in cache:
            ys = fset(t, lo)
            cache[tup] = (sum(ys), [sum(ys[pts[i]:pts[i + 1]]) for i in range(len(pts) - 1)])
        v, sl = cache[tup]
        res.append((lo, hi, v, sl, term_data(t, lo)))
    return res


# ---------------------------------------------------------------- Lean emission

def lean_list(E: list[int], Q: int) -> str:
    if E == list(range(Q)):
        return f"List.range {Q}"
    return "[" + ", ".join(str(x) for x in E) + "]"


def emit_etab(t: Table) -> str:
    bands = []
    for c in range(t.c0, t.H):
        if bands and bands[-1][2] == t.E[c]:
            bands[-1][1] = c
        else:
            bands.append([c, c, t.E[c]])
    lines = ["def Etab (c : ℕ) : List ℕ :="]
    lines.append(f"  if c < {t.c0} then [] else")
    for a, b, E in bands:
        lines.append(f"  if c < {b + 1} then {lean_list(E, t.Q)} else")
    lines.append("  []")
    return "\n".join(lines)


def build(t: Table, module: str, ns: str, c1_chunk: int, ychunk: int, per_part: int, argv: str) -> tuple[dict, dict]:
    """returns ({module_name: lean_text}, info).  Modules: <module>Tab (data, C1, tbl, S1), <module>F1.. (|F_k| blocks,
    `per_part` blocks each: the kernel's memory grows with the number of declarations checked in ONE process, so the
    work is spread over several modules), and <module> (S2 assembly + the final theorem)."""
    c1n = check_c1(t)
    S1 = sum(len(t.Ec(c)) for c in range(t.c0, t.H))
    blocks = blocks_of_top(t, ychunk)
    pts = y_splits(t.P, ychunk)
    S2 = sum((hi - lo) * v for lo, hi, v, _, _ in blocks)
    D = t.m * S1 + t.H * t.P - S2
    assert D > 0
    delta = Fraction(D, 2 * t.H * t.P)
    # cross-check against the independent certificate code
    import certificate
    with contextlib.redirect_stdout(io.StringIO()):
        cert = certificate.compute(str(t.path))
    assert cert["J"] == t.J and cert["P"] == t.P and cert["G"] == t.G, "grid mismatch with certificate.py"
    assert cert["delta"] == delta, f"density mismatch: lean_gen {delta} vs certificate.py {cert['delta']}"
    assert cert["emit"] == Fraction(S1, t.Q), "emitter mass mismatch"
    assert cert["top"] == t.H - Fraction(S2, t.P), "top mass mismatch"
    assert cert["n_c1"] == c1n, f"C1 triple count mismatch {cert['n_c1']} vs {c1n}"
    num, den = delta.numerator, delta.denominator
    H, c0, Q, J, L, P, m = t.H, t.c0, t.Q, t.J, t.L, t.P, t.m
    bb = (J + 1) * (J + 1)
    K = 0
    for _ in range(L + 1):
        K = bb * (2 * H + K)
    r = len(pts) - 1
    nparts = max(1, -(-len(blocks) // per_part))
    size = -(-len(blocks) // nparts)
    parts = [blocks[i:i + size] for i in range(0, len(blocks), size)]
    names = {"tab": module + "Tab", "main": module, "F": [f"{module}F{i + 1}" for i in range(len(parts))]}

    def header(title: str, imports: list, what: str) -> list:
        h = [f"import Erdos.Proofs.{i}" for i in imports]
        h += [f"/-! # Erdos 867 - density {num}/{den}: {title} (GENERATED)", "",
              f"GENERATED by `problems/0867/lean_gen.py` from `problems/0867/data/{t.path.name}` (sha256 prefix {t.sha}).",
              f"Command: `{argv}`.  Do not edit by hand; regenerate.", "",
              f"Grid: G = {t.G} cells, emitter cells {c0} <= c < {H}, Q = {Q}, J = {J}, L = {L}, P = {P} = Q * {t.m}.",
              what,
              "The generic proof is `Erdos.Proofs.P0867Gen` (namespace `Erdos867Gen`); `ConsecutiveSumFree` is the verbatim copy of",
              "the upstream formal-conjectures definition (c83a94d) in `Erdos.Proofs.P0867` (namespace `Erdos867Night`).",
              "Kernel `decide` only: no `native_decide`, no `sorry`. -/", "",
              f"namespace {ns}", "open Erdos867Gen", ""]
        return h

    files = {}

    # ---------------- Tab
    out = header("table data, (C1), the `Params` instance, S1", ["P0867Gen"],
                 f"Certificate numbers (recomputed by the generator, cross-checked against `certificate.py`): "
                 f"`S1 = sum |E_c| = {S1}` (emitter mass {Fraction(S1, Q)}); {c1n} (C1) triples.")
    w = out.append
    w("/-- the residue table (`E_c` = the allowed residues mod Q in emitter cell c) -/")
    w(emit_etab(t))
    w("")
    w(f"theorem Etab_lt : ∀ c ∈ List.range' {c0} ({H} - {c0}), ∀ e ∈ Etab c, e < {Q} := by decide +kernel")
    w("")
    cells = list(range(c0, H))
    chunks = [cells[i:i + c1_chunk] for i in range(0, len(cells), c1_chunk)]
    for i, ch in enumerate(chunks):
        w(f"theorem C1_chunk{i} : ∀ c ∈ List.range' {ch[0]} {len(ch)}, C1PropB {c0} {H} {Q} {J} Etab c := by decide +kernel")
        w("")
    w("/-- **(C1)** for the whole table (kernel evaluation in chunks, bitmask form; no `native_decide`). -/")
    w(f"theorem C1B : ∀ c ∈ List.range' {c0} ({H} - {c0}), C1PropB {c0} {H} {Q} {J} Etab c := by")
    w("  intro c hc")
    w("  rw [List.mem_range'_1] at hc")
    for i, ch in enumerate(chunks):
        if i < len(chunks) - 1:
            w(f"  by_cases h{i} : c < {ch[-1] + 1}")
            w(f"  · exact C1_chunk{i} c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)")
        else:
            w(f"  exact C1_chunk{i} c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)")
    w("")
    w(f"theorem C1 : ∀ c ∈ List.range' {c0} ({H} - {c0}), C1Prop {c0} {H} {Q} {J} Etab c :=")
    w("  fun c hc => C1Prop_of_B (C1B c hc)")
    w("")
    w("/-- the table as an `Erdos867Gen.Params` (all grid inequalities are checked here) -/")
    w("def tbl : Erdos867Gen.Params where")
    for f_, v_ in [("H", H), ("c0", c0), ("Q", Q), ("J", J), ("L", L), ("P", P)]:
        w(f"  {f_} := {v_}")
    w("  E := Etab")
    for f_ in ["hQ", "hc0", "hcH", "hP"]:
        w(f"  {f_} := by norm_num")
    w("  hE := Etab_lt")
    for f_ in ["hJ", "hL", "hQP"]:
        w(f"  {f_} := by norm_num")
    w("  hPQ := by decide")
    w("  hC1 := C1")
    w("")
    w(f"/-- `S1 = ∑ |E_c| = {S1}` -/")
    w(f"theorem sum_E : ∑ c ∈ Finset.Ico {c0} {H}, (tbl.E c).toFinset.card = {S1} := by decide +kernel")
    w("")
    w(f"end {ns}")
    files[names["tab"]] = "\n".join(out) + "\n"

    # ---------------- F parts
    for pi, part in enumerate(parts):
        out = header(f"|F_k| blocks, part {pi + 1} of {len(parts)}", [names["tab"]],
                     "Blocks (maximal runs of top cells with equal `E_(k/j)`, hence equal `|F_k|`): "
                     + ", ".join(f"[{lo},{hi})" for lo, hi, *_ in part) + ".")
        w = out.append
        for lo, hi, v, sl, ms in part:
            w(f"/-- the `(modulus, mask)` data of the terms `j = 2..{J}` of F_{lo} (the kernel checks it against `jm`) -/")
            w(f"def ms_{lo} : List (ℕ × ℕ) := [" + ", ".join(f"({a}, {b})" for a, b in ms) + "]")
            w("")
            w(f"theorem ms_{lo}_eq : (List.range' 2 (tbl.J - 1)).map (tbl.jm {lo}) = ms_{lo} := by decide +kernel")
            w("")
            for i in range(r):
                w(f"theorem FcntB_{lo}_{i} : Params.cntIcoM ms_{lo} {pts[i]} {pts[i + 1]} = {sl[i]} := by decide +kernel")
                w("")
            w(f"theorem FcntB_{lo} : tbl.FcntB {lo} = {v} := by")
            w(f"  have e0 := tbl.FcntB_eq_M {lo} (show tbl.P = {P} from rfl) ms_{lo}_eq")
            for i in range(r - 1):
                w(f"  have s{i} := Params.cntIcoM_add ms_{lo} (show {pts[i]} ≤ {pts[i + 1]} by norm_num) (show {pts[i + 1]} ≤ {P} by norm_num)")
            for i in range(r):
                w(f"  have h{i} := FcntB_{lo}_{i}")
            w("  omega")
            w("")
            w(f"theorem FcntBlk_{lo} : ∑ k ∈ Finset.Ico {lo} {hi}, tbl.FcntB k = ({hi} - {lo}) * {v} :=")
            w(f"  tbl.FcntB_block FcntB_{lo} (by decide +kernel)")
            w("")
        w(f"end {ns}")
        files[names["F"][pi]] = "\n".join(out) + "\n"

    # ---------------- main
    out = header("S2 and the final theorem", names["F"],
                 f"`S2 = sum_(k >= H) |F_k| = {S2}` (top mass {H - Fraction(S2, P)}), `D = m S1 + H P - S2 = {D}`, "
                 f"delta = D / (2 H P) = {num}/{den} = {float(delta):.9f}; the defect-count constant of "
                 f"`Erdos867Gen.Params.N5` is `lev {bb} {2 * H} {L + 1} = {K}`.")
    w = out.append
    w(f"/-- `S2 = ∑_(H <= k < 2H) |F_k| = {S2}` (so the top mass is `{H - Fraction(S2, P)}`). -/")
    w(f"theorem sum_FcntB : ∑ k ∈ Finset.Ico {H} {2 * H}, tbl.FcntB k = {S2} := by")
    rw_lines = []
    for lo, hi, *_ in blocks[:-1]:
        rw_lines.append(
            f"← Finset.sum_Ico_consecutive _ (show {lo} ≤ {hi} by norm_num) (show {hi} ≤ {2 * H} by norm_num), FcntBlk_{lo}")
    rw_lines.append(f"FcntBlk_{blocks[-1][0]}")
    w("  rw [" + ",\n    ".join(rw_lines) + "]")
    w("  norm_num")
    w("")
    w(f"/-- **Density {num}/{den}.**  There is a constant `C` such that for every `N` there is a consecutive-sum-free")
    w(f"`A ⊆ [1, N]` with `|A| ≥ ({num}/{den}) N - C`  (here `C = {D} + {K}`; the proof is `Erdos867Gen.density`). -/")
    w(f"theorem erdos867_density_{num}_{den} :")
    w("    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Erdos867Night.ConsecutiveSumFree A ∧")
    w(f"      (({num} / {den} : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by")
    w(f"  obtain ⟨C, hC⟩ := Erdos867Gen.density tbl (S1 := {S1}) (S2 := {S2}) (D := {D}) (m := {m})")
    w("    (by norm_num [tbl]) sum_E sum_FcntB (by norm_num [tbl])")
    w("  refine ⟨C, fun N => ?_⟩")
    w("  obtain ⟨A, hA, hcsf, hcard⟩ := hC N")
    w("  refine ⟨A, hA, hcsf, ?_⟩")
    w(f"  have e : (({D} : ℕ) : ℝ) / ((2 * tbl.H * tbl.P : ℕ) : ℝ) = {num} / {den} := by")
    w("    norm_num [tbl]")
    w("  rw [e] at hcard")
    w("  exact hcard")
    w("")
    w(f"end {ns}")
    files[names["main"]] = "\n".join(out) + "\n"
    info = dict(num=num, den=den, S1=S1, S2=S2, D=D, m=m, P=P, J=J, L=L, H=H, c0=c0, Q=Q, K=K,
                blocks=blocks, chunks=[(ch[0], len(ch)) for ch in chunks], c1_triples=c1n, modules=list(files))
    return files, info


def build_839(info: dict, t: Table, module: str, ns: str, module839: str, ns839: str, argv: str) -> str:
    """the Erdos #839 instance module for the table: `Erdos839Gen.erdos839_gen` applied to `<ns>.tbl` with the same
    certificate numbers as the 867 density theorem (`<ns>.sum_E`, `<ns>.sum_FcntB`)."""
    num, den, S1, S2, D, m = info["num"], info["den"], info["S1"], info["S2"], info["D"], info["m"]
    delta = Fraction(num, den)
    H, c0, Q, J, L, P = t.H, t.c0, t.Q, t.J, t.L, t.P
    prev = Fraction(13837, 25200)  # the previous best (table G = 420, Q = 24), Erdos.Proofs.P0839
    freud = Fraction(19, 36)
    out = []
    w = out.append
    w("import Mathlib")
    w("import Erdos.Proofs.P0839Gen")
    w(f"import Erdos.Proofs.{module}")
    w("")
    w(f"/-! # Erdos 839 - an infinite sum-of-consecutive-free sequence of upper density `>= {num}/{den}` (GENERATED)")
    w("")
    w(f"GENERATED by `problems/0867/lean_gen.py --emit-839` from `problems/0867/data/{t.path.name}` (sha256 prefix {t.sha}).")
    w(f"Command: `{argv}`.  Do not edit by hand; regenerate.")
    w("")
    w("Instantiates the table-generic `Erdos839Gen.erdos839_gen` (`Erdos.Proofs.P0839Gen`) for the #867 table")
    w(f"`G = {t.G}`, `Q = {Q}`, `c0 = {c0}`, `J = {J}`, `L = {L}`, `P = {P}` (`{ns}.tbl`), whose certificate numbers are")
    w(f"`S1 = {S1}`, `S2 = {S2}`, `m = {m}` (`P = Q m`), `D = m S1 + H P - S2 = {D}`, so that")
    w(f"`D / (2 H P) = {D} / {2 * H * P} = {num} / {den} = {float(delta):.9f}`.")
    w("`SumOfConsecutiveFree` and `upperDensity` are the verbatim upstream definitions copied in `Erdos.Proofs.P0839`")
    w("(formal-conjectures c83a94d).  Blueprint and honesty notes: `problems/0839/README.md`. -/")
    w("")
    w(f"namespace {ns839}")
    w(f"open {ns}")
    w("")
    w("/-- **Main theorem.**  There is an infinite strictly increasing sequence of positive integers, none the sum of")
    w("consecutive earlier terms (upstream `Erdos839.SumOfConsecutiveFree`), whose range has upper density at least")
    w(f"`{num} / {den}`. -/")
    w(f"theorem erdos839_upper_density_{num}_{den} :")
    w("    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839Night.SumOfConsecutiveFree a ∧")
    w(f"      ({num} / {den} : ℝ) ≤ Erdos839Night.upperDensity (Set.range a) := by")
    w(f"  obtain ⟨a, h1, h2, h3, h4⟩ := Erdos839Gen.erdos839_gen tbl (S1 := {S1}) (S2 := {S2}) (D := {D})")
    w(f"    (m := {m}) (by norm_num [tbl]) sum_E sum_FcntB (by norm_num [tbl]) (by norm_num)")
    w("  refine ⟨a, h1, h2, h3, ?_⟩")
    w(f"  have e : (({D} : ℕ) : ℝ) / ((2 * tbl.H * tbl.P : ℕ) : ℝ) = {num} / {den} := by")
    w("    norm_num [tbl]")
    w("  rw [e] at h4")
    w("  exact h4")
    for name, c, doc in (("freud", freud, "Freud's `19/36`"),
                         ("13837_25200", prev, "`13837/25200` (`Erdos.Proofs.P0839`)")):
        if delta > c:
            w("")
            w(f"/-- the constant beats {doc} -/")
            w(f"theorem erdos839_exceeds_{name} :")
            w("    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839Night.SumOfConsecutiveFree a ∧")
            w(f"      ({c.numerator} / {c.denominator} : ℝ) < Erdos839Night.upperDensity (Set.range a) := by")
            w(f"  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_upper_density_{num}_{den}")
            w("  exact ⟨a, h1, h2, h3, lt_of_lt_of_le (by norm_num) h4⟩")
    w("")
    w(f"end {ns839}")
    return "\n".join(out) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("table", help="table JSON (data/construction_G*_Q*.json)")
    ap.add_argument("--module", default=None, help="Lean module base name, e.g. P0867Q72 (default derived from file name)")
    ap.add_argument("--namespace", default=None, help="Lean namespace of the generated modules (default Erdos867_<module>)")
    ap.add_argument("--out-dir", default=None, help="directory for the generated .lean files (lean/Erdos/Proofs); default: print the numbers only")
    ap.add_argument("--c1-chunk", type=int, default=15, help="emitter cells per (C1) kernel-decide chunk (memory knob)")
    ap.add_argument("--y-chunk", type=int, default=8000, help="max size of a y-slice of [0,P) per kernel-decide |F_k| count (memory knob)")
    ap.add_argument("--blocks-per-part", type=int, default=4, help="top-cell blocks per generated F module (the kernel leaks ~0.35 GB per block)")
    ap.add_argument("--info", action="store_true", help="only print the computed numbers (no Lean output)")
    ap.add_argument("--emit-839", action="store_true", help="also write the Erdos #839 instance module (see the docstring)")
    ap.add_argument("--module-839", default=None, help="Lean module name of the #839 instance (default: --module with P0867 -> P0839)")
    ap.add_argument("--namespace-839", default=None, help="namespace of the #839 instance (default: --namespace with Erdos867 -> Erdos839)")
    a = ap.parse_args(argv)
    path = Path(a.table).resolve()
    t = Table(path)
    stem = path.stem.replace("construction_", "").replace("_", "")
    module = a.module or f"P0867{stem}"
    ns = a.namespace or f"Erdos867_{module}"
    cmd = "py problems/0867/lean_gen.py " + " ".join(sys.argv[1:] if argv is None else argv)
    files, info = build(t, module, ns, a.c1_chunk, a.y_chunk, a.blocks_per_part, cmd)
    if a.info or not a.out_dir:
        print(json.dumps(info, default=str, indent=1))
        return 0
    if a.emit_839:
        m839 = a.module_839 or module.replace("P0867", "P0839", 1)
        n839 = a.namespace_839 or (ns.replace("Erdos867", "Erdos839", 1) if ns.startswith("Erdos867") else f"Erdos839_{module}")
        assert m839 != module and n839 != ns, "the #839 module/namespace must differ from the #867 ones"
        files[m839] = build_839(info, t, module, ns, m839, n839, cmd)
        info["modules"] = list(files)
    od = Path(a.out_dir)
    od.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (od / f"{name}.lean").write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {len(files)} modules to {od}: {', '.join(files)}")
    print(f"delta = {info['num']}/{info['den']}, S1 = {info['S1']}, S2 = {info['S2']}, D = {info['D']}, "
          f"{len(info['blocks'])} F-blocks, {len(info['chunks'])} C1 chunks, C1 triples {info['c1_triples']}")
    print("lines that lean/Erdos.lean must import (`erdos verify` requires EVERY module of the problem to be imported there):")
    for name in files:
        print(f"import Erdos.Proofs.{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
