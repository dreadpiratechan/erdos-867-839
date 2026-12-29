r"""Phase 6: Tight rigorous finite error constant C and explicit 20*f(n) > 11*n threshold.

Given any exact mixed-period interval-row CSF certificate (u_i, v_i, p_i, R_i) with u_i > 0,
v_i <= 1/2, top half (1/2, 1] all integers, and exact (C1) satisfied:

Let T_N be the candidate set:
  T_N = { x in (u_i N, v_i N] : x mod p_i in R_i } U (N/2, N]
and let A_N be formed by greedy-from-below deletion of every x in T_N that is a sum of
>= 2 consecutive already-kept elements of A_N.

1. RIGOROUS ALL-N DELETION BOUND (directed charging):
   Every deleted element z in T_N \ A_N has a witnessing consecutive block W of A_N
   with |W| = k >= 2, sum W = z <= N.
   - Type 1 (cross-boundary block): W meets >= 2 distinct rows (where the top half (1/2, 1]
     counts as the final row). Let its first element lie in row i, and let exactly r >= 1
     of its k elements lie in rows > i (so k - r >= 1 lie in rows <= i, and the block MUST
     straddle the boundary v_i N between row i and row i+1!).
     *Crucial sharpness:* For each triple (i, k, r) with 1 <= r < k, there is AT MOST ONE
     consecutive block of A_N of length k having its (k-r)-th element <= v_i N and its
     (k-r+1)-th element > v_i N!
     Its minimum possible sum is > ((k - r) u_i + r u_{i+1}) N (where for the top row, u = 1/2).
     Wait: to be strictly safe when the first element lies in row i' <= i, use min_{i' <= i} u_{i'}?
     NO! We assign i to be the row of the *last* element <= v_i N (Wait: if the block spans >2
     rows, say rows a < b < c, we can charge it to the boundary *after* the row a of its FIRST
     element — then ALL k - r elements before the cut have first element > u_a N, and the other
     k - r - 1 elements are > u_a N too! And the r elements after the cut are ALL > u_{a+1} N!).
     Therefore: for EVERY valid triple (a, k, r) with (k - r) u_a + r u_{a+1} < 1,
     there is AT MOST 1 Type-1 deleted element.
     Moreover, let D1_half be the count of triples (a, k, r) with (k - r) u_a + r u_{a+1} < 1/2.
   - Type 2 (single-row block): W lies entirely inside a single row c (with u_c < 1/2,
     since 2 * (1/2) = 1 so no block inside (1/2, 1] sums to <= N).
     Because (C1) rules out pure blocks inside a single row, W must strictly straddle at least
     one earlier deleted element d in row c (so d < max W <= N - (k-1) u_c N <= N - u_c N).
     In particular, if u_c >= 1/2 no Type-2 deletion occurs.
     More sharply: every deleted element d in row c with d < N - u_c N can generate at most
     sum_{k : d + (k-1) u_c N < N} (k - 1) <= ... direct Type-2 children. Even tighter:
     for any fixed d in row c and fixed k >= 2, the block straddles d at one of (k-1) positions,
     and its sum satisfies z > d + (k-1) u_c N (since at least one element exceeds d and the
     other k-1 elements lie in row c, each > u_c N)!
     So we propagate exact upper bounds level-by-level on the number of deleted elements in
     each normalized interval [t, 1)!

2. EXACT PERIODIC ROUNDING ERROR:
   For a row (u, v, p, R), |{x in (uN, vN] : x mod p in R}| - (v - u) (|R|/p) N
   equals exact residue counts over [0, vN] minus [0, uN], which is strictly periodic in N
   with period L_round = lcm of { den(u) * p / gcd(den(u)*p, num(u)), ... } (in fact
   den(u)*p and den(v)*p always suffice!).
   WAIT: if L_round is small (e.g. c15d has L_round = 120 * 144 = 17,280? Wait: 1/8*144=18,
   2/15*144=96/5, etc., so L_round = 5 * 144 = 720? Even exact check over all N mod L_round!),
   we compute the EXACT minimum of |T_N| - delta * N over a FULL period!

Usage:
  python src/python/tight_error.py <cert.json> [--verify-small 2000]
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import sys
from fractions import Fraction
from typing import List, Tuple

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from verify_interval import load_rows, verify_rows, check_finite_N, Row


def count_type1_and_type2(rows: List[Row]) -> dict:
    """Compute a rigorous upper bound on |T_N \\ A_N| independent of N."""
    # Build contiguous row list including any gaps (empty rows do not create elements, so omit gaps!)
    # Wait: define row cuts at v_i for every non-empty emitter row i, with the next non-empty row's left
    # endpoint as next_u[i]! (For the last emitter row, next_u = 1/2.)
    n = len(rows)
    all_u = [r[0] for r in rows] + [Fraction(1, 2)]
    all_v = [r[1] for r in rows] + [Fraction(1, 1)]

    # Type-1 triples (a, k, r): block starts in row a (0 <= a < n), length k >= 2,
    # exactly r elements (1 <= r < k) strictly after v_a (so in rows >= a+1, hence each > all_u[a+1]).
    # Wait: if there is a gap between row a and row a+1, next element is > all_u[a+1] >= all_v[a]!
    # And the first element is > all_u[a], all (k-r) elements in row a are > all_u[a],
    # wait: could the block have elements in rows a, a+1, ..., so > (k-r)*all_u[a] + r*all_u[a+1]?
    # YES! Because first (k-r) elements are ALL in row a (so each > all_u[a]), and remaining r
    # elements are ALL in rows >= a+1 (so each > all_u[a+1])!
    # Uniqueness: for fixed (a, k, r), the block is the UNIQUE consecutive slice of A_N of length k
    # whose (k-r)-th element is the (r_left)-th element counting down from the end of A_N ∩ row a!
    # WAIT: could row a have *fewer* than k-r elements? Then 0 such blocks exist!
    # Could the cut *after* row a have *two* distinct blocks with same (a, k, r)?
    # NO! Because the block consists of the LAST (k-r) elements of A_N <= v_a N and the FIRST r
    # elements of A_N > v_a N! Completely unique!
    type1_triples = []  # (min_sum_frac, a, k, r)
    for a in range(n):
        ua = all_u[a]
        unext = all_u[a + 1]
        k = 2
        while True:
            if (k - 1) * ua + unext >= 1:
                break
            for r in range(1, k):
                msum = (k - r) * ua + r * unext
                if msum < 1:
                    type1_triples.append((msum, a, k, r))
            k += 1

    # Propagate Type-2 children rigorously using interval lower bounds!
    # Every deleted element d in (0, 1) sits in some row c with u_c <= d (if d > 1/2, it has NO children
    # because 2*(1/2) = 1!).
    # Wait: if d is a deleted element in row c (so d > u_c, and d <= v_c), any Type-2 block W inside row c
    # strictly straddling d has length k >= 2, at least 1 element > d, and k-1 other elements > u_c,
    # AND in fact ALL elements in row c satisfy > u_c! So z = sum W > d + (k-1)*u_c.
    # For each k >= 2, there are at most (k-1) blocks of length k strictly straddling d.
    # Also note: which row can a child z land in? z is in (k*u_c, min(1, k*v_c)]!
    # Wait: to be 100% rigorous (since we don't track exact position inside a row, just lower bound s):
    # Track a queue of (s_lower, multiplicity) where s_lower is a proven strict lower bound on z/N!
    # Wait — for Type-1 element (msum, a, k, r), we know its sum > msum * N, so it lies in some row c
    # with v_c > msum (and u_c >= max? No, only u_c <= some value, so conservatively take
    # u_eff(s) = min { u_c : v_c > s } = smallest u_c of ANY emitter row that reaches above s!).
    # Notice: because rows are sorted and disjoint, u_eff(s) is simply the u_c of the row containing s
    # (or if s is in a gap, the next non-empty row's u_c)!
    def row_u_at_or_above(s: Fraction) -> Fraction | None:
        if s >= Fraction(1, 2):
            return None
        for u, v, _, _ in rows:
            if v > s:
                return u
        return None

    # Exact BFS/memoized branching tree count! Every node has s > 1/4, each step adds >= u_min >= 1/8,
    # so depth <= 6! Wait: use DP grouped by exact Fraction s (tiny state space!).
    from collections import Counter
    cur_layer: Counter[Fraction] = Counter()
    for msum, a, k, r in type1_triples:
        if msum < Fraction(1, 2):
            cur_layer[msum] += 1

    total_type1 = len(type1_triples)
    total_type2 = 0
    layer_counts = []
    # Also check max Type-2 bound per node (very tight!)
    depth = 0
    while cur_layer:
        depth += 1
        nxt_layer: Counter[Fraction] = Counter()
        t2_here = 0
        for s, mult in cur_layer.items():
            # Wait: a deleted element d with d/N > s could lie in ANY row c with v_c > s and u_c < 1/2.
            # If it lies in row c, a Type-2 block of length k >= 2 straddling d has sum > d + (k-1)*u_c.
            # Taking the WORST case row c with v_c > s: since rows are disjoint and sorted, the row
            # with the SMALLEST u_c among those with v_c > s is simply row_u_at_or_above(s)!
            # (Wait: could a deleted element d > s actually sit in a *later* row c' > c where u_{c'} > u_c?
            # YES, and there u_{c'} > u_c gives FEWER children and a LARGER lower bound s + (k-1)*u_{c'} > s + (k-1)*u_c!
            # So using u = row_u_at_or_above(s) is strictly conservative for BOTH child count AND child lower bound!)
            u = row_u_at_or_above(s)
            if u is None:
                continue
            k = 2
            while True:
                # Sharpest bound: for a length-k block w_1 < ... < w_k straddling d > s*N
                # with w_p < d < w_{p+1} (1 <= p <= k-1), there are (k-p) elements > d > s*N
                # and p elements in row c > u*N!
                # Check if the smallest possible sum (p = k-1) is already >= 1:
                if (k - 1) * min(u, s) + max(u, s) >= 1:
                    break
                for p_left in range(1, k):
                    ns = p_left * u + (k - p_left) * s
                    if ns < 1:
                        t2_here += mult
                        if ns < Fraction(1, 2):
                            nxt_layer[ns] += mult
                k += 1
        total_type2 += t2_here
        layer_counts.append({"depth": depth, "parents": sum(cur_layer.values()), "children": t2_here})
        cur_layer = nxt_layer

    # Also compute exact rounding error over a FULL period L_round!
    # For each row (u, v, p, R), |{x in (uN, vN] : x mod p in R}| = F(vN, p, R) - F(uN, p, R)
    # where F(X, p, R) = (floor(X) // p)*|R| + #{r in R : r <= floor(X) % p} (Wait: exclude 0? Since uN >= 0,
    # for x in (uN, vN], x >= 1, so F(vN) - F(uN) counts x with floor(uN) < x <= floor(vN), exact!).
    # Exact period L_round of F(q*N, p, R) - q*(|R|/p)*N:
    # When N increases by L, q*L must be an integer multiple of p!
    L_round = 1
    for u, v, p, _ in rows:
        # u * L ≡ 0 (mod p) <=> (u.num * L) / u.den is divisible by p <=> L divisible by u.den * p / gcd(u.num, p)
        for q in (u, v):
            need = q.denominator * p // math.gcd(q.numerator, p)
            L_round = math.lcm(L_round, need)
    # Top half (N/2, N] has N - floor(N/2) = ceil(N/2), error = ceil(N/2) - N/2 in {0, 1/2}, period 2
    L_round = math.lcm(L_round, 2)

    return {
        "type1_count": total_type1,
        "type1_below_half": sum(1 for m, *_ in type1_triples if m < Fraction(1, 2)),
        "type2_upper_bound": total_type2,
        "total_deletions_bound": total_type1 + total_type2,
        "type2_layers": layer_counts,
        "rounding_period": L_round,
        "type1_below_half_samples": [(str(m), a, k, r) for m, a, k, r in type1_triples if m < Fraction(1, 2)],
    }


def build_full_candidate_rows(rows: List[Row]) -> List[Row]:
    """Expand emitter rows + exact un-forbidden top-half atomic rows (u, v, loc_lcm, allowed_res)."""
    u_min = min(u for u, _, _, r in rows if r)
    Jmax = int(Fraction(1, 1) / u_min)
    if Fraction(1, 1) / u_min == Jmax:
        Jmax -= 1
    from verify_interval import window_sums_mod, tile_mask
    segs = []
    pts = {Fraction(1, 2), Fraction(1, 1)}
    for i, (u, v, p, res) in enumerate(rows):
        if not res:
            continue
        for j in range(2, Jmax + 1):
            if j * u >= 1:
                break
            mod = j * p
            T = window_sums_mod(res, p, j, mod)
            a = max(Fraction(1, 2), j * u)
            b = min(Fraction(1, 1), j * v)
            if b > a:
                pts.add(a); pts.add(b)
                segs.append((a, b, mod, T))
    spts = sorted(pts)
    full_rows = list(rows)
    for idx in range(len(spts) - 1):
        a, b = spts[idx], spts[idx + 1]
        mid = (a + b) / 2
        active = [(m, T) for sa, sb, m, T in segs if sa < mid < sb]
        loc_P = 1
        for m, _ in active:
            loc_P = math.lcm(loc_P, m)
        forb_mask = 0
        for m, T in active:
            forb_mask |= tile_mask(T, m, loc_P)
        allowed = [r for r in range(loc_P) if not ((forb_mask >> r) & 1)]
        full_rows.append((a, b, loc_P, allowed))
    return full_rows


def exact_min_rounding_error(rows: List[Row], delta: Fraction, L_round: int) -> dict:
    """Compute exact min_{0 <= N < L_round} (|T_N| - delta * N) over ALL rows (emitter + top-half allowed)."""
    full_rows = build_full_candidate_rows(rows)
    # Compute true exact rounding period across emitter + top-half atomic rows!
    L_full = 1
    for u, v, p, _ in full_rows:
        for q in (u, v):
            need = q.denominator * p // math.gcd(q.numerator, p)
            L_full = math.lcm(L_full, need)
    if L_full > 2_000_000:
        # Analytic worst-case rounding loss: each row loses at most 1 per residue class? No,
        # |F(vN) - F(uN) - (v-u)(|R|/p)N| <= min(|R|, p - |R|) (actually <= |R| strictly!)
        bound = sum(len(r[3]) for r in full_rows)
        return {"skipped": True, "rounding_period": L_full, "analytic_bound": bound,
                "reason": f"full rounding_period {L_full} > 2M; using analytic bound <= {bound}"}

    row_data = []
    for u, v, p, res in full_rows:
        rset = set(res)
        pref = [0] * p
        c = 0
        for r in range(p):
            if r in rset:
                c += 1
            pref[r] = c
        row_data.append((u.numerator, u.denominator, v.numerator, v.denominator, p, len(res), pref))

    D = delta.denominator
    num = delta.numerator
    min_scaled = None
    max_scaled = None
    min_N = -1
    max_N = -1
    for N in range(L_full):
        tn = 0
        for un, ud, vn, vd, p, rc, pref in row_data:
            lo = (un * N) // ud
            hi = (vn * N) // vd
            cnt_hi = (hi // p) * rc + pref[hi % p]
            cnt_lo = (lo // p) * rc + pref[lo % p]
            tn += cnt_hi - cnt_lo
        diff = D * tn - num * N
        if min_scaled is None or diff < min_scaled:
            min_scaled = diff
            min_N = N
        if max_scaled is None or diff > max_scaled:
            max_scaled = diff
            max_N = N
    min_fr = Fraction(min_scaled, D)
    max_fr = Fraction(max_scaled, D)
    return {
        "skipped": False,
        "rounding_period": L_full,
        "min_error_exact": str(min_fr),
        "min_error_float": float(min_fr),
        "min_N": min_N,
        "max_error_exact": str(max_fr),
        "max_error_float": float(max_fr),
        "max_N": max_N,
        "worst_rounding_loss": float(-min_fr) if min_fr < 0 else 0.0,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=pathlib.Path)
    ap.add_argument("--verify-small", type=int, default=0)
    args = ap.parse_args()

    rows = load_rows(args.cert)
    vr = verify_rows(rows)
    assert vr["c1_violations"] == 0, f"C1 failed: {vr}"
    delta = Fraction(vr["delta"])
    print(f"=== TIGHT ERROR ANALYSIS: {args.cert.name} ===")
    print(f"  delta = {delta} = {float(delta):.12f}, n_rows={len(rows)}")

    # Note: analytic worst-case rounding bound per row <= |R| (at most +1 per endpoint class, actually <= |R|/2)
    analytic_round_loss = sum(len(r[3]) for r in rows) + 1
    del_info = count_type1_and_type2(rows)
    print(f"  Type-1 deletions bound: {del_info['type1_count']} (below 1/2: {del_info['type1_below_half']})")
    print(f"  Type-2 deletions bound: {del_info['type2_upper_bound']}  layers={del_info['type2_layers']}")
    print(f"  Total deletions bound:  {del_info['total_deletions_bound']}")
    print(f"  Exact rounding period:  {del_info['rounding_period']}")
    print(f"  Type-1 < 1/2 samples:   {del_info['type1_below_half_samples']}")

    r_info = exact_min_rounding_error(rows, delta, del_info["rounding_period"])
    print("  Rounding error:", json.dumps(r_info))
    round_loss = r_info["worst_rounding_loss"] if not r_info["skipped"] else r_info["analytic_bound"]
    C_exact = del_info["total_deletions_bound"] + round_loss
    C_ceil = math.ceil(C_exact)
    print(f"  >>> RIGOROUS ALL-N CONSTANT: C <= {C_exact:.6f}  (integer C = {C_ceil}) <<<")

    if delta > Fraction(11, 20):
        gap = delta - Fraction(11, 20)
        n0 = math.ceil(Fraction(C_ceil, 1) / gap) + 1
        print(f"  >>> RIGOROUS 20*f(n) > 11*n THRESHOLD (from C alone): n >= {n0:,} (gap={gap}) <<<")

    if args.verify_small > 0:
        max_obs_loss = -1e9
        for N in range(1, args.verify_small + 1):
            fr = check_finite_N(rows, N, delta)
            assert fr["violations"] == 0, f"Violation at N={N}!"
            if fr["offset"] > max_obs_loss:
                max_obs_loss = fr["offset"]
        print(f"  Empirical check N=1..{args.verify_small}: 0 violations, max observed loss={max_obs_loss:.3f} (<= {C_ceil})")


if __name__ == "__main__":
    main()
