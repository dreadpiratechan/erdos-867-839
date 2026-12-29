"""Generate compact minimal-period Lean 4.27.0 data module (`C15dData.lean`) for ANY CSF JSON.

Outputs a ZERO-Mathlib certificate module importing only `Erdos.Proofs.IntervalCert`:
  - Merged minimal-period rows (emitter + top-half allowed) as `Nat` bitmasks
  - Exact integer discrepancy bounds `(dLo, dHi)` per row (for `O(q)` kernel `checkDisc`)
  - Exact kernel `decide` theorems:
      rows_len_ok, discBounds_len_ok, valid_ok, pure_ok, disc_all_ok,
      type1_card_ok, depth1_ok, type2_card_ok
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from verify_interval import load_rows, verify_rows
from tight_error import build_full_candidate_rows, count_type1_and_type2


def minimal_period(p: int, res: list[int]) -> tuple[int, list[int]]:
    rset = set(res)
    for d in range(1, p + 1):
        if p % d == 0 and all((r in rset) == (((r + d) % p) in rset) for r in range(p)):
            return d, [r for r in range(d) if r in rset]
    return p, sorted(rset)


def int_disc_bounds(p: int, res: list[int]) -> tuple[int, int]:
    """Exact min and max of p * prefMod(bits, p, r) - |R| * r for 0 <= r < p."""
    rset = set(res)
    k = len(res)
    c = 0
    vals = [0]  # r = 0
    for r in range(1, p):
        if r % p in rset:
            c += 1
        vals.append(p * c - k * r)
    return min(vals), max(vals)


def main():
    cert = pathlib.Path(sys.argv[1])
    out_lean = pathlib.Path(sys.argv[2])
    ns = sys.argv[3] if len(sys.argv) > 3 else "Erdos867C15dTight"

    rows_in = load_rows(cert)
    vr = verify_rows(rows_in)
    assert vr["c1_violations"] == 0
    delta = Fraction(vr["delta"])
    Jmax = vr["Jmax"]

    full = build_full_candidate_rows(rows_in)
    split = len(rows_in)

    # Merge adjacent identical minimal-period rows ONLY within emitter half or within top half
    merged = []
    for idx, (u, v, p, res) in enumerate(full):
        half_tag = 0 if idx < split else 1
        qm, rm = minimal_period(p, res)
        if merged and merged[-1][0] == half_tag and merged[-1][2] == u and merged[-1][3] == qm and merged[-1][4] == rm:
            merged[-1] = (half_tag, merged[-1][1], v, qm, rm)
        else:
            merged.append((half_tag, u, v, qm, rm))
    new_split = sum(1 for r in merged if r[0] == 0)

    di = count_type1_and_type2(rows_in)
    t1 = di["type1_count"]
    t2 = di["type2_upper_bound"]
    d_del = t1 + t2

    tot_round = Fraction(0)
    tot_dens = Fraction(0)
    row_lines = []
    disc_lines = []
    for _, u, v, q, rm in merged:
        bits = 0
        for r in rm:
            bits |= 1 << r
        dlo, dhi = int_disc_bounds(q, rm)
        loss = Fraction(dhi - dlo + len(rm), q)
        tot_round += loss
        tot_dens += (v - u) * Fraction(len(rm), q)
        row_lines.append(f"  ⟨{u.numerator}, {u.denominator}, {v.numerator}, {v.denominator}, {q}, {len(rm)}, {hex(bits)}⟩")
        assert dlo <= 0 and dhi >= 0, f"unexpected disc sign: {(dlo, dhi)}"
        disc_lines.append(f"  ({-dlo}, {dhi})")

    assert tot_dens == delta, f"density mismatch: {tot_dens} vs {delta}"
    C_exact = d_del + tot_round
    C_ceil = math.ceil(C_exact)

    lines = [
        "import Erdos.Proofs.IntervalCert",
        "",
        f"/-! # Generated Tight Interval-Row Certificate Data ({cert.name})",
        f"    delta = {delta.numerator}/{delta.denominator} = {float(delta):.12f}",
        f"    rows = {len(merged)} (split = {new_split}, Jmax = {Jmax})",
        f"    D_del = {d_del} (T1 = {t1}, T2 = {t2}), R_op = {tot_round} = {float(tot_round):.6f}",
        f"    C_ceil = {C_ceil} -/",
        "",
        f"namespace {ns}",
        "open Erdos867Interval",
        "",
        "def rows : List Row := [",
        ",\n".join(row_lines),
        "]",
        "",
        "def discBounds : List (Nat × Nat) := [",
        ",\n".join(disc_lines),
        "]",
        "",
        f"def splitIdx : Nat := {new_split}",
        f"def jMax : Nat := {Jmax}",
        f"def delBound : Nat := {d_del}",
        f"def rhoNum : Nat := {delta.numerator}",
        f"def rhoDen : Nat := {delta.denominator}",
        f"def roundCeil : Nat := {math.ceil(tot_round)}",
        f"def constC : Nat := {C_ceil}",
        "",
        f"theorem rows_len_ok : rows.length = {len(merged)} := by decide",
        "",
        f"theorem discBounds_len_ok : discBounds.length = {len(merged)} := by decide",
        "",
        "theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide",
        "",
        "theorem pure_ok : checkPureRows rows splitIdx jMax = true := by decide",
        "",
        "theorem disc_all_ok :",
        "    (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by",
        "  decide",
        "",
        f"theorem type1_card_ok : (type1List rows splitIdx jMax).length = {t1} := by decide",
        "",
        "theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide",
        "",
        f"theorem type2_card_ok : (type2List rows splitIdx jMax).length = {t2} := by decide",
        "",
        f"end {ns}",
        "",
    ]
    out_lean.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out_lean}: {len(merged)} rows (split={new_split}), delta={delta}, D_del={d_del}, R_op={float(tot_round):.4f}, C={C_ceil}")


if __name__ == "__main__":
    main()