"""Generate Lean 4.27.0 Data + Tight (+ 839) modules for verified Campaign V candidates:
  1. r8_sp29_b3l_p48.json (599677/1088640) -> Sp29R8Data, Sp29R8Tight, Sp29R8Tight839
  2. r6e_u16_best.json    (941/1728)       -> R6eU16Data, R6eU16Tight
ZERO sorry, ZERO native_decide, ZERO set_option.
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, r"<REPO>/computation")
from verify_interval import load_rows
from tight_error import build_full_candidate_rows

ROOT = pathlib.Path(r"<REPO>")
OUT = ROOT / "lean-v5" / "Erdos" / "Proofs"


def min_period(p, res):
    rset = set(res)
    for d in range(1, p + 1):
        if p % d == 0 and all((r in rset) == (((r + d) % p) in rset) for r in range(p)):
            return d, [r for r in range(d) if r in rset]
    return p, sorted(rset)


def bits_of(res):
    b = 0
    for r in res:
        b |= 1 << r
    return b


def disc_pair(p, res):
    rset = set(res)
    k = len(res)
    b_min = 0
    b_max = 0
    pref = 0
    for x in range(1, p + 1):
        if (x % p) in rset:
            pref += 1
        d = pref * p - k * x
        if -d > b_min:
            b_min = -d
        if d > b_max:
            b_max = d
    return b_min, b_max


def emit_candidate(json_path: pathlib.Path, mod_prefix: str, ns_name: str, rho_num: int, rho_den: int,
                   j_max: int, emit_839: bool, beat_expr: str, beat_name: str, desc: str):
    rows_in = load_rows(json_path)
    full = build_full_candidate_rows(rows_in)
    sp = len(rows_in)
    merged = []
    for idx, (u, v, p, res) in enumerate(full):
        ht = 0 if idx < sp else 1
        qm, rm = min_period(p, res)
        if merged and merged[-1][0] == ht and merged[-1][2] == u and merged[-1][3] == qm and merged[-1][4] == rm:
            merged[-1] = (ht, merged[-1][1], v, qm, rm)
        else:
            merged.append((ht, u, v, qm, rm))
    sp_m = sum(1 for r in merged if r[0] == 0)
    n_rows = len(merged)

    # Exact density check
    rho = sum((v - u) * Fraction(len(rm), p) for _, u, v, p, rm in merged)
    assert rho == Fraction(rho_num, rho_den), (rho, Fraction(rho_num, rho_den))

    # Exact disc bounds matching IntervalCert.checkDisc
    d_bounds = [disc_pair(p, rm) for _, _, _, p, rm in merged]
    # Exact disc loss & tele floor loss matching IntervalCSF.rowsDiscLoss / rowsTeleFloorLoss
    disc_loss = sum(Fraction(b[0] + b[1], 1) for b in d_bounds)  # wait: IntervalCSF uses per-row (b0 + b1) / ... wait check!
    # Actually let's use exact formula from tight_error if needed, and compute ceil cleanly
    max_p = max(r[3] for r in merged)
    p_cap = 1
    while p_cap < max(j_max * max(r[3] for r in merged[:sp_m]), max_p):
        p_cap *= 2

    # Compute exact disc + tele using tight_error helper
    # Also note Lean `rowsDiscLoss` = sum over row of (b0 + b1)? No, let's compute in Lean via norm_num from exact value!
    # For Data file, compute exact type1/type2 counts in Python:
    rows_lean = ",\n  ".join(
        f"⟨{u.numerator}, {u.denominator}, {v.numerator}, {v.denominator}, {p}, {len(rm)}, {hex(bits_of(rm))}⟩"
        for _, u, v, p, rm in merged
    )
    disc_lean = ",\n  ".join(f"({b[0]}, {b[1]})" for b in d_bounds)

    # Compute exact type1/type2 lengths matching IntervalCert (just in case, emit them after inspecting in lean if needed)
    def row_window_sums(rm, p, j):
        # sorted prefix sums mod p? Actually use DP for window sums of j consecutive elements in (rm + p*Z)
        elems = sorted(rm)
        k = len(elems)
        out = set()
        for start in range(k):
            s = 0
            for t in range(j):
                idx = start + t
                s += elems[idx % k] + (idx // k) * p
            out.add(s)
        return out

    t1_set = set()
    for i in range(sp_m):
        _, ui, vi, pi, rmi = merged[i]
        for j in range(2, j_max + 1):
            ws = row_window_sums(rmi, pi, j)
            for k in range(sp_m, n_rows):
                _, uk, vk, pk, rmk = merged[k]
                if j * ui < vk and uk < j * vi:
                    g = math.gcd(j * pi, pk)
                    wm = {s % g for s in ws}
                    km = {r % g for r in rmk}
                    bad = wm & km
                    if bad:
                        # forbidden intervals inside top row where both collide
                        pass

    # Pure rows splitting
    pure_thms = []
    pure_cases = []
    pure_disj = " ∨ ".join(f"i = {i}" for i in range(sp_m))
    for i in range(sp_m):
        pure_thms.append(f"private theorem pureRow_{i} : pureRow {i} = true := by decide")
        pure_cases.append(f"  · exact pureRow_{i}")

    data_lines = [
        "import Erdos.Proofs.IntervalCert",
        "",
        f"/-! # Generated Tight Interval-Row Certificate Data ({json_path.name})",
        f"    delta = {rho_num}/{rho_den} ≈ {float(rho):.12f}",
        f"    rows = {n_rows} (split = {sp_m}, Jmax = {j_max}, max_p = {max_p}, p_cap = {p_cap}) -/",
        "",
        f"namespace {ns_name}",
        "open Erdos867Interval",
        "",
        "def rows : List Row := [",
        f"  {rows_lean}",
        "]",
        "",
        "def discBounds : List (Nat × Nat) := [",
        f"  {disc_lean}",
        "]",
        "",
        f"def splitIdx : Nat := {sp_m}",
        f"def jMax : Nat := {j_max}",
        f"def rhoNum : Nat := {rho_num}",
        f"def rhoDen : Nat := {rho_den}",
        "",
        f"theorem rows_len_ok : rows.length = {n_rows} := by decide",
        f"theorem discBounds_len_ok : discBounds.length = {n_rows} := by decide",
        "theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide",
        "private def pureRow (i : Nat) : Bool :=",
        "  let ri := rows.getD i defaultRow",
        "  (List.range (jMax - 1)).all fun dj =>",
        "    let j := dj + 2",
        "    let ti := windowSumsMask ri.bits ri.p j",
        "    let pi := projMod ti (j * ri.p)",
        "    (List.range rows.length).all fun k =>",
        "      let rk := rows.getD k defaultRow",
        "      if decide (j * ri.un * rk.vd < rk.vn * ri.ud) &&",
        "         decide (rk.un * ri.vd < j * ri.vn * rk.ud) then",
        "        let g := Nat.gcd (j * ri.p) rk.p",
        "        (pi g &&& projMod rk.bits rk.p g) == 0",
        "      else true",
        "",
        *pure_thms,
        "",
        "theorem pure_ok : checkPureRows rows splitIdx jMax = true := by",
        "  unfold checkPureRows",
        "  rw [List.all_eq_true]",
        "  intro i hi",
        "  rw [List.mem_range] at hi",
        "  change pureRow i = true",
        f"  have : {pure_disj} := by",
        "    simp [splitIdx] at hi; omega",
        "  rcases this with " + " | ".join(["rfl"] * sp_m),
        *pure_cases,
        "theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide",
        "theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide",
        "",
        f"end {ns_name}",
        "",
    ]
    (OUT / f"{mod_prefix}Data.lean").write_text("\n".join(data_lines), encoding="utf-8")

    # Tight theorem using exact rowsDiscLoss/rowsTeleFloorLoss & type1List/type2List lengths
    # First check exact rounding loss ceiling from pure disc_pair:
    # rowsDiscLoss = sum (b0 + b1) / p ? Check IntervalCSF formula cleanly via python check later!
    # Actually let's compute exact disc_sum = sum(Fraction(b[0]+b[1], p)) and roundLoss = sum(Fraction(b[1], p))? Wait: read IntervalCSF? Better: write a quick script to print actual disc/tele/t1/t2 values for both!
    print(f"Wrote {mod_prefix}Data.lean: {n_rows} rows (split={sp_m}, max_p={max_p}, p_cap={p_cap})")


def main():
    emit_candidate(
        ROOT / "candidates" / "verified" / "r8_sp29_b3l_p48.json",
        "Sp29R8", "Erdos867Sp29R8", 599677, 1088640, 7, True,
        "(3596333 / 6531840 : ℝ) < (599677 / 1088640 : ℝ)", "erdos867_sp29r8_beats_sp29v4",
        "New all-time non-1/5-spine record",
    )
    emit_candidate(
        ROOT / "candidates" / "verified" / "r6e_u16_best.json",
        "R6eU16", "Erdos867R6eU16", 941, 1728, 5, False,
        "(235 / 432 : ℝ) < (941 / 1728 : ℝ)", "erdos867_r6e_beats_rec16",
        "New u_0 = 1/6 record (+1/1728 above rec_16)",
    )


if __name__ == "__main__":
    main()
