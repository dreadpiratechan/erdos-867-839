"""Compute the O(p)-per-row exact rounding discrepancy bound (kernel-friendly for Lean 4.27.0!).

For ANY periodic row (u, v, p, R) with 0 <= u < v <= 1, let:
  F(X) = #{ x in {1, ..., X} : x mod p in R }
  d(X) = F(X) - (|R| / p) * X
Since d(X) is STRICTLY PERIODIC in X with period p, for ALL integers X >= 0:
  min_d <= d(X) <= max_d
where min_d = min_{0 <= r < p} d(r) and max_d = max_{0 <= r < p} d(r).
Therefore, for ALL integers N >= 1:
  #{ x in (floor(uN), floor(vN)] : x mod p in R }
    = F(floor(vN)) - F(floor(uN))
    = (|R|/p) * (floor(vN) - floor(uN)) + d(floor(vN)) - d(floor(uN))
    >= (|R|/p) * (vN - uN - 1) + min_d - max_d   [since floor(vN) > vN - 1 and floor(uN) <= uN]
    = (v - u)*(|R|/p)*N - (max_d - min_d + |R|/p).

Even sharper! Notice floor(vN) = vN - {vN}, floor(uN) = uN - {uN}:
  since d(X) - (|R|/p)*{qN} combines, the period of F(floor(qN)) - q*(|R|/p)*N is just
  L_q = den(q) * p / gcd(num(q), p) (often tiny, e.g., 12..1440)!
We compute BOTH:
  1. Ultra-fast O(p) bound (max_d - min_d + |R|/p) per row — instant in Lean `decide`!
  2. Tight O(den(q)*p) endpoint-by-endpoint bound (separating upper/lower endpoints).
  3. Exact full-period min (for comparison).
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from verify_interval import load_rows, verify_rows
from tight_error import build_full_candidate_rows, count_type1_and_type2


def row_oscillation(p: int, res: list[int]) -> tuple[Fraction, Fraction, Fraction]:
    """Return (min_d, max_d, max_d - min_d + |R|/p) for d(r) = F(r) - (|R|/p)*r, 0 <= r < p."""
    k = len(res)
    if k == 0:
        return Fraction(0), Fraction(0), Fraction(0)
    rset = set(res)
    f = 0
    vals = [Fraction(0)]  # r = 0 -> F(0) = 0 (since x in {1..X})
    for r in range(1, p):
        if r in rset:
            f += 1
        vals.append(Fraction(f) - Fraction(k * r, p))
    mn, mx = min(vals), max(vals)
    # Tight upper bound on loss: since floor(vN) > vN - 1 and floor(uN) <= uN
    return mn, mx, (mx - mn) + Fraction(k, p)


def endpoint_oscillation(q: Fraction, p: int, res: list[int]) -> tuple[Fraction, Fraction]:
    """Exact min, max of F(floor(q*N)) - q*(|R|/p)*N over all N mod L_q."""
    k = len(res)
    if k == 0:
        return Fraction(0), Fraction(0)
    rset = set(res)
    pref = [0] * p
    c = 0
    for r in range(1, p):
        if r in rset:
            c += 1
        pref[r] = c
    # Note: for r = 0, F(0) = 0; pref[0] = 0; full block of length p has k elements (including r=0)
    pref_full = [0] * p
    c = 0
    for r in range(p):
        if r in rset:
            c += 1
        pref_full[r] = c
    un, ud = q.numerator, q.denominator
    L = ud * p // math.gcd(un, p)
    vals = []
    for N in range(L):
        X = (un * N) // ud
        fx = (X // p) * k + pref_full[X % p]
        vals.append(Fraction(fx) - q * Fraction(k * N, p))
    return min(vals), max(vals)


def analyze(path: pathlib.Path) -> None:
    rows = load_rows(path)
    vr = verify_rows(rows)
    delta = Fraction(vr["delta"])
    full_rows = build_full_candidate_rows(rows)
    del_info = count_type1_and_type2(rows)
    D_del = del_info["total_deletions_bound"]

    print(f"=== O(p) & O(den*p) LEAN-FRIENDLY ROUNDING ANALYSIS: {path.name} ===")
    print(f"  delta = {delta} = {float(delta):.12f}, D_del = {D_del} (T1={del_info['type1_count']}, T2={del_info['type2_upper_bound']})")

    sum_op = Fraction(0)
    sum_end = Fraction(0)
    sum_ops = 0
    sum_end_ops = 0
    for u, v, p, res in full_rows:
        if not res:
            continue
        _, _, loss_op = row_oscillation(p, res)
        sum_op += loss_op
        sum_ops += p

        mn_v, _ = endpoint_oscillation(v, p, res)
        _, mx_u = endpoint_oscillation(u, p, res)
        loss_end = mx_u - mn_v
        sum_end += loss_end
        sum_end_ops += v.denominator * p // math.gcd(v.numerator, p) + u.denominator * p // math.gcd(u.numerator, p)

    # Also test grouping top-half atomic rows or checking pure complement on (1/2, 1]!
    print(f"  Method 1 (O(p) per-row):       round_loss <= {float(sum_op):.4f}  total_ops={sum_ops:7d}  C <= {math.ceil(D_del + sum_op)}")
    print(f"  Method 2 (O(den*p) endpoint):  round_loss <= {float(sum_end):.4f}  total_ops={sum_end_ops:7d}  C <= {math.ceil(D_del + sum_end)}")

    # Even BETTER: combine adjacent top-half intervals? Wait: what about pure
    # complement: |T_top| = |(N/2, N]| - |forb_top|, and each (i, j) emitted forbidden set?
    # Actually check Method 2 per-row breakdown (top 5 worst rows)
    worst = []
    for u, v, p, res in full_rows:
        mn_v, _ = endpoint_oscillation(v, p, res)
        _, mx_u = endpoint_oscillation(u, p, res)
        worst.append((float(mx_u - mn_v), str(u), str(v), p, len(res)))
    worst.sort(reverse=True)
    print("  Worst 5 rows (endpoint loss):")
    for l, u, v, p, k in worst[:5]:
        print(f"    ({u:>7s}, {v:>7s}] p={p:5d} k={k:5d} loss={l:.4f}")


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        analyze(pathlib.Path(arg))
