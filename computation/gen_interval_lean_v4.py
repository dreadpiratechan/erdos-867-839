"""Generate Lean 4.27.0 v4 certificate data modules (ZERO Mathlib imports).

Supports:
  - Upgrade A (`erdos867_tight_tele`): shared-endpoint floor telescoping (`rowsTeleFloorLoss`)
  - Compact `O(rows)` pure-Lean checkpoint covers (`IntervalCover.checkCoverChain`)!
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction
from typing import List, Tuple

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
    rset = set(res)
    k = len(res)
    c = 0
    vals = [0]
    for r in range(1, p):
        if r % p in rset:
            c += 1
        vals.append(p * c - k * r)
    return min(vals), max(vals)


def compute_peak_cover_chain(merged, d_del: int, lo_start: int, hi_end: int, window: int = 120) -> List[int]:
    """Compute minimal peak-picking checkpoint list M_1..M_t covering [lo_start, hi_end]."""
    prefs = []
    for _, u, v, q, rm in merged:
        rset = set(rm)
        pm = [0] * (q + 1)
        for x in range(1, q + 1):
            pm[x] = pm[x - 1] + (1 if (x % q) in rset else 0)
        prefs.append((u.numerator, u.denominator, v.numerator, v.denominator, q, len(rm), pm))

    def ucard(M: int) -> int:
        tot = 0
        for un, ud, vn, vd, p, k, pm in prefs:
            a = (un * M) // ud
            b = (vn * M) // vd
            if b > a:
                tot += ((b // p) * k + pm[b % p]) - ((a // p) * k + pm[a % p])
        return tot

    cur = lo_start
    cps: List[int] = []
    while cur <= hi_end:
        best_reach = -1
        best_M = -1
        for M in range(cur, max(1, cur - window) - 1, -1):
            lb = ucard(M) - d_del
            if 20 * lb > 11 * M:
                reach = (20 * lb - 1) // 11
                if reach >= cur and reach > best_reach:
                    best_reach = reach
                    best_M = M
        if best_M < 0:
            raise RuntimeError(f"Peak cover failed at cur={cur} (lo_start={lo_start}, hi_end={hi_end})")
        cps.append(best_M)
        cur = best_reach + 1
    return cps


def generate_data_lean(
    cert: pathlib.Path,
    out_lean: pathlib.Path,
    ns: str,
    cover_lo: int | None = None,
    with_cover: bool = False,
) -> dict:
    rows_in = load_rows(cert)
    vr = verify_rows(rows_in)
    assert vr["c1_violations"] == 0, f"{cert.name} has C1 violations!"
    delta = Fraction(vr["delta"])
    Jmax = vr["Jmax"]

    full = build_full_candidate_rows(rows_in)
    split = len(rows_in)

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

    tot_disc = Fraction(0)
    tot_tele = Fraction(0)
    tot_dens = Fraction(0)
    tot_naive_round = Fraction(0)
    row_lines = []
    disc_lines = []
    for i, (_, u, v, q, rm) in enumerate(merged):
        bits = 0
        for r in rm:
            bits |= 1 << r
        dlo, dhi = int_disc_bounds(q, rm)
        tot_disc += Fraction(dhi - dlo, q)
        tot_naive_round += Fraction(dhi - dlo + len(rm), q)
        d_i = Fraction(len(rm), q)
        if i + 1 < len(merged) and v == merged[i + 1][1]:
            d_n = Fraction(len(merged[i + 1][4]), merged[i + 1][3])
            if d_i > d_n:
                tot_tele += (d_i - d_n) * Fraction(v.denominator - 1, v.denominator)
        elif v < Fraction(1):
            tot_tele += d_i * Fraction(v.denominator - 1, v.denominator)
        tot_dens += (v - u) * d_i
        row_lines.append(f"  ⟨{u.numerator}, {u.denominator}, {v.numerator}, {v.denominator}, {q}, {len(rm)}, {hex(bits)}⟩")
        assert dlo <= 0 and dhi >= 0
        disc_lines.append(f"  ({-dlo}, {dhi})")

    assert tot_dens == delta
    tele_round_exact = tot_disc + tot_tele
    tele_round_ceil = math.ceil(tele_round_exact)
    C_tele = d_del + tele_round_ceil
    gap = delta - Fraction(11, 20)
    n_tail = math.floor(C_tele / float(gap)) + 1 if gap > 0 else 0
    # Safety check exact rational inequality: rho * n_tail - C_tele > 11/20 * n_tail
    while not (delta * n_tail - C_tele > Fraction(11, 20) * n_tail):
        n_tail += 1

    max_p = max(q for _, _, _, q, _ in merged)
    max_jp = max(Jmax * q for tag, _, _, q, _ in merged if tag == 0)
    assert max_p <= 16384 and max_jp <= 16384, f"Period exceeds 16384: max_p={max_p}, max_jp={max_jp}"

    imports = ["import Erdos.Proofs.IntervalCert"]
    cps: List[int] = []
    if with_cover and cover_lo is not None:
        cps = compute_peak_cover_chain(merged, d_del, cover_lo, n_tail - 1, window=120)

    lines = imports + [
        "",
        f"/-! # Generated Tight Interval-Row Certificate Data ({cert.name})",
        f"    delta = {delta.numerator}/{delta.denominator} = {float(delta):.12f}",
        f"    rows = {len(merged)} (split = {new_split}, Jmax = {Jmax}, max_p = {max_p}, max_jp = {max_jp})",
        f"    D_del = {d_del} (T1 = {t1}, T2 = {t2})",
        f"    Upgrade A (tele): disc = {float(tot_disc):.4f}, tele_floor = {float(tot_tele):.4f}, total = {float(tele_round_exact):.4f} <= {tele_round_ceil}",
        f"    C_tele = {C_tele} (vs naive {d_del + math.ceil(tot_naive_round)}), N_tail = {n_tail} -/",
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
        f"def teleCeil : Nat := {tele_round_ceil}",
        f"def constC : Nat := {C_tele}",
        f"def tailThreshold : Nat := {n_tail}",
        "",
        f"theorem rows_len_ok : rows.length = {len(merged)} := by decide",
        f"theorem discBounds_len_ok : discBounds.length = {len(merged)} := by decide",
        "theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide",
        "theorem pure_ok : checkPureRows rows splitIdx jMax = true := by decide",
        "theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide",
        f"theorem type1_card_ok : (type1List rows splitIdx jMax).length = {t1} := by decide",
        "theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide",
        f"theorem type2_card_ok : (type2List rows splitIdx jMax).length = {t2} := by decide",
        "",
        f"end {ns}",
        "",
    ]
    out_lean.write_text("\n".join(lines), encoding="utf-8")
    return {
        "ns": ns,
        "delta": str(delta),
        "n_rows": len(merged),
        "split": new_split,
        "jMax": Jmax,
        "max_p": max_p,
        "max_jp": max_jp,
        "t1": t1,
        "t2": t2,
        "d_del": d_del,
        "disc": float(tot_disc),
        "tele": float(tot_tele),
        "tele_ceil": tele_round_ceil,
        "C_tele": C_tele,
        "C_naive": d_del + math.ceil(tot_naive_round),
        "n_tail": n_tail,
        "cover_lo": cover_lo,
        "cover_checkpoints": cps,
    }


if __name__ == "__main__":
    cert = pathlib.Path(sys.argv[1])
    out = pathlib.Path(sys.argv[2])
    ns = sys.argv[3]
    info = generate_data_lean(cert, out, ns)
    print(info)
