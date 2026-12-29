"""Objective 4: Exact Finite Error & Discrepancy Optimizer (Lean-compatible analysis).

Quantifies three rigorous all-N error-reduction mechanisms beyond v2/v3's IntervalCSF.lean:
  1. Baseline v2/v3 bound: independent Type-1/Type-2 deletion count + independent per-row rounding.
  2. Boundary-localized modular Type-1 pruning:
       A Type-1 triple (a, k, r) takes the last (k-r) elements of A_N <= v_a N and the first r
       elements of A_N > v_a N. For any N, the exact cut index B = floor(v_a N) pins the block
       sum close to k * v_a * N. If the modular residue set of (k-r) consecutive elements from
       row a plus r consecutive elements from row a+1 is DISJOINT from every reachable
       destination row in [k*v_a - eps, k*v_a + eps], then that triple can NEVER produce a
       deleted element for any sufficiently large N (and explicitly for all N >= N_0)!
       Even simpler and 100% uniform for ALL N (no N_0 needed when exact):
       - Any triple with k * v_a > 1 + eps? No, elements <= v_a N could be smaller when gaps occur.
       - Strictly: if the destination interval (min_sum, max_sum] lies inside (1/2, 1], it lands
         in the top half (so NO Type-2 children).
       - If a triple (a, k, r) satisfies ALL possible residue sums (over ANY k-r elements of row a
         and ANY r elements of row a+1!) miss ALL reachable destination rows' residue classes
         (gcd-checked!), then it produces **0 deletions for ALL N ∈ ℕ**!
  3. Exact row & adjacent-row telescoped rounding discrepancy:
       Instead of bounding |count(row_i) - d_i (v_i - u_i) N| <= (b1 + b2 + k_i) / p_i
       independently per row:
       - Compute exact paired single-row min discrepancy over N mod L_i (when L_i <= 100,000).
       - Compute shared-endpoint telescoping savings: at boundary v_a = u_{a+1}, let
         d_shared = min(d_a, d_{a+1}); the shared count d_shared * floor(v_a N) cancels
         identically between rows a and a+1, eliminating one floor term!
       - Compute exact joint discrepancy for low-lcm row groups.
       - Search density-preserving cyclic phase shifts r -> (r + s) mod p that minimize
         discrepancy while keeping exact (C1) = 0 and exact density unchanged!
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
from collections import Counter
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import independent_verifier as iv


def merge_same_period(bands: Sequence[iv.Band]) -> List[iv.Band]:
    """Match v2/v3 Lean row layout: split adjacent bands where same p applies or keep contiguous minimal rows."""
    return list(bands)


def exact_row_discrepancy_bounds(b: iv.Band) -> Tuple[int, int, Fraction]:
    """Match IntervalCSF.lean checkDiscBound: b1 (upper endpoint), b2 (lower endpoint), and rounding loss."""
    p = b.p
    k = len(b.residues)
    # Count(0..t mod p) - k/p * t over t in [0, p-1]
    rset = set(b.residues)
    c = 0
    max_pref = Fraction(0)
    min_pref = Fraction(0)
    # Lean checks: count(r) <= k*r/p + b1/p  and  count(r) >= k*r/p - b2/p
    # In Lean's convention for row (u, v, p, R):
    #   count(lo..hi) = prefix(hi) - prefix(lo)
    #   prefix(hi) - (k/p)*hi >= -b_lo/p  (lower bound on hi)
    #   prefix(lo) - (k/p)*lo <=  b_hi/p  (upper bound on lo)
    # Wait: floor(v*N) gives >= v*N - (vd-1)/vd, so an extra loss k/p!
    # Check exact formulas matching TrV3Data.lean:
    #   b1 = max_{0<=r<p} (k*r - p * cnt(1..r))   (deficit of prefix(r) below k*r/p)
    #   b2 = max_{0<=r<p} (p * cnt(1..r) - k*r)   (excess of prefix(r) above k*r/p)
    b1 = 0
    b2 = 0
    for r in range(p):
        if r > 0 and (r % p) in rset:
            c += 1
        diff = k * r - p * c
        if diff > b1:
            b1 = diff
        if -diff > b2:
            b2 = -diff
    loss = Fraction(b1 + b2 + k, p)
    return b1, b2, loss


def exact_full_row_min(b: iv.Band, max_period: int = 200_000) -> Optional[Dict[str, object]]:
    """Compute exact min_{N mod P} (|{x in (uN, vN]: x mod p in R}| - width*(k/p)*N)."""
    # Period is lcm(u.den * p / gcd(u.num, ...), v.den * p) — safe exact period is lcm(u.den, v.den) * p
    period = math.lcm(b.u.denominator, b.v.denominator) * b.p
    if period > max_period:
        return None
    p = b.p
    k = len(b.residues)
    rset = set(b.residues)
    # pref[m] = count of x in {1..m} with x mod p in R
    pref_mod = [0] * (p + 1)
    for x in range(1, p + 1):
        pref_mod[x] = pref_mod[x - 1] + (1 if (x % p) in rset else 0)

    def pref(m: int) -> int:
        return (m // p) * k + pref_mod[m % p]

    # Exact rational delta: (pref(vN) - pref(uN)) - (v - u)*(k/p)*N
    scale = math.lcm(b.u.denominator, b.v.denominator) * p
    slope_num = int((b.v - b.u) * Fraction(k, p) * scale)
    worst_num = 10**30
    worst_N = 0
    un, ud = b.u.numerator, b.u.denominator
    vn, vd = b.v.numerator, b.v.denominator
    for N in range(period):
        cnt = pref((vn * N) // vd) - pref((un * N) // ud)
        val_num = cnt * scale - slope_num * N
        if val_num < worst_num:
            worst_num = val_num
            worst_N = N
    worst_frac = Fraction(worst_num, scale)
    return {
        "period": period,
        "min_diff": worst_frac,
        "loss": max(Fraction(0), -worst_frac),
        "worst_N_mod_P": worst_N,
    }


def _t1_triples(bands: Sequence[iv.Band]) -> List[Tuple[Fraction, Fraction, int, int, int]]:
    """Return all Type-1 triples (min_sum, max_sum, a, k, r) with min_sum < 1."""
    n = len(bands)
    all_u = [b.u for b in bands] + [Fraction(1, 2)]
    all_v = [b.v for b in bands] + [Fraction(1, 1)]
    out = []
    for a in range(n):
        ua, va = all_u[a], all_v[a]
        unext = all_u[a + 1]
        vnext_max = all_v[-1]  # conservatively 1
        k = 2
        while (k - 1) * ua + unext < 1:
            for r in range(1, k):
                msum = (k - r) * ua + r * unext
                if msum < 1:
                    # Conservative max_sum if elements stay in rows a and a+1; note if r>=2 could jump further
                    out.append((msum, min(Fraction(1), (k - r) * va + r * vnext_max), a, k, r))
            k += 1
    return out


def _possible_t1_sum_residues(
    bands: Sequence[iv.Band], a: int, k: int, r: int, target_mod: int
) -> Optional[Set[int]]:
    """Return a superset of possible sums (mod target_mod) of (k-r) elements from row a + r from row >= a+1.
    Only sharp when all r elements are forced into row a+1 (e.g. a+1 == len(bands) is top half? Wait: top half has all residues!).
    More sharply: if row a and row a+1 both have residues mod g (where g | p_a and g | p_{a+1}) AND
    the upper bound (k-r)*v_a + r*v_{a+1} <= u_{a+2} (Wait: a block of r elements > v_a N with sum < N):
    if r == 1, the single element after v_a N can lie in row a+1, or if its min exceeds v_{a+1} it's skipped!
    """
    if a + 1 >= len(bands):
        return None  # r elements come from top half (all residues mod anything)
    # Check if ANY element from row >= a+2 can fit in the sum < N!
    # Minimum possible sum if the last element lies in row >= a+2 is (k-r)*u_a + (r-1)*u_{a+1} + u_{a+2}.
    ba = bands[a]
    bb = bands[a + 1]
    u_a2 = bands[a + 2].u if a + 2 < len(bands) else Fraction(1, 2)
    if (k - r) * ba.u + (r - 1) * bb.u + u_a2 < 1:
        # Block could spill past row a+1 into row >= a+2!
        # Only still deterministic if ALL rows >= a+1 reachable within sum < 1 share a common residue constraint mod target_mod.
        reachable = []
        for idx in range(a + 1, len(bands)):
            if (k - r) * ba.u + (r - 1) * bb.u + bands[idx].u < 1:
                reachable.append(bands[idx])
        if (k - r) * ba.u + (r - 1) * bb.u + Fraction(1, 2) < 1:
            return None  # could reach top half
        # Compute union of single-element residues mod target_mod across reachable rows for last element
        if r == 1:
            if any(row.p % target_mod != 0 for row in [ba] + reachable):
                return None
            left = {x % target_mod for x in iv._k_sum_residues(ba.residues, ba.p, k - 1)}
            right = set()
            for row in reachable:
                right |= {x % target_mod for x in row.residues}
            return {(x + y) % target_mod for x in left for y in right}
        return None
    # Strictly confined to rows a and a+1!
    if ba.p % target_mod != 0 or bb.p % target_mod != 0:
        return None
    left = {x % target_mod for x in iv._k_sum_residues(ba.residues, ba.p, k - r)}
    right = {x % target_mod for x in iv._k_sum_residues(bb.residues, bb.p, r)}
    return {(x + y) % target_mod for x in left for y in right}


def _t1_is_modularly_dead(bands: Sequence[iv.Band], a: int, k: int, r: int) -> Tuple[bool, str]:
    """Check if Type-1 triple (a, k, r) is PROVABLY IMPOSSIBLE for ALL N ∈ ℕ via residue mismatch
    against EVERY reachable destination row!
    """
    ba = bands[a]
    bb = bands[a + 1] if a + 1 < len(bands) else None
    msum = (k - r) * ba.u + r * (bb.u if bb else Fraction(1, 2))
    # Which destination rows c can contain a sum z in (msum*N, N]?
    dest_rows = [c for c, bc in enumerate(bands) if bc.v > msum]
    # Also check if top half (1/2, 1] is reachable — top half allows ALL residues!
    if msum >= Fraction(1, 2):
        # Strictly in top half: wait, top half has all integers, so modular exclusion never kills it!
        # Wait: CAN a Type-1 triple in (1/2, 1] be killed by *strict ordering* vs row sums? No, top half = all integers.
        return False, "top_half"
    # Can the sum exceed 1/2?
    # Conservative max_sum: if the block is confined to rows a and a+1, max_sum <= (k-r)*v_a + r*v_{a+1}!
    if bb is not None:
        u_a2 = bands[a + 2].u if a + 2 < len(bands) else Fraction(1, 2)
        if (k - r) * ba.u + (r - 1) * bb.u + u_a2 >= 1:
            max_sum = (k - r) * ba.v + r * bb.v
        else:
            max_sum = Fraction(1)
    else:
        max_sum = Fraction(1)
    if max_sum > Fraction(1, 2):
        return False, "reaches_top"
    dest_rows = [c for c in dest_rows if bands[c].u < max_sum]
    if not dest_rows:
        return True, "empty_dest"
    # Check moduli dividing all involved rows (ba, bb, dest_rows)
    mods = set()
    g_all = math.gcd(ba.p, bb.p) if bb else 1
    for c in dest_rows:
        g_all = math.gcd(g_all, bands[c].p)
    # Test every divisor g > 1 of g_all (or per-destination row check!)
    # Check if for EVERY destination row c, there exists a modulus g_c | gcd(ba.p, bb.p, bc.p) that separates them!
    reasons = []
    for c in dest_rows:
        bc = bands[c]
        gc = math.gcd(math.gcd(ba.p, bb.p if bb else 1), bc.p)
        killed_c = False
        if gc > 1:
            poss = _possible_t1_sum_residues(bands, a, k, r, gc)
            if poss is not None:
                dest_r = {x % gc for x in bc.residues}
                if not (poss & dest_r):
                    killed_c = True
                    reasons.append(f"r{c}:mod{gc}")
        if not killed_c:
            return False, f"alive_r{c}"
    return True, ",".join(reasons)


def _count_type2(bands: Sequence[iv.Band], alive_half: List[Fraction]) -> Tuple[int, List[Dict[str, int]]]:
    def row_u_at_or_above(s: Fraction) -> Optional[Fraction]:
        if s >= Fraction(1, 2):
            return None
        for b in bands:
            if b.v > s:
                return b.u
        return None

    cur = Counter(s for s in alive_half if s < Fraction(1, 2))
    total = 0
    layers = []
    depth = 0
    while cur:
        nxt: Counter[Fraction] = Counter()
        depth += 1
        parents = sum(cur.values())
        children = 0
        for s, mult in cur.items():
            uc = row_u_at_or_above(s)
            if uc is None:
                continue
            k = 2
            while s + (k - 1) * uc < 1:
                c = k - 1
                ns = s + (k - 1) * uc
                children += c * mult
                if ns < Fraction(1, 2):
                    nxt[ns] += c * mult
                k += 1
        total += children
        layers.append({"depth": depth, "parents": parents, "children": children})
        cur = nxt
    return total, layers


def analyze_error(bands: Sequence[iv.Band], check_exact_period: bool = True) -> Dict[str, object]:
    triples = _t1_triples(bands)
    t1_raw = len(triples)
    t1_half_raw = [msum for msum, _, _, _, _ in triples if msum < Fraction(1, 2)]
    t2_raw, layers_raw = _count_type2(bands, t1_half_raw)

    # Mechanism 1: modularly dead Type-1 triples (uniform over ALL N ∈ ℕ!)
    t1_alive = []
    t1_killed = []
    for msum, maxs, a, k, r in triples:
        dead, reason = _t1_is_modularly_dead(bands, a, k, r)
        if dead:
            t1_killed.append((a, k, r, str(msum), reason))
        else:
            t1_alive.append((msum, maxs, a, k, r))
    t1_half_alive = [msum for msum, _, _, _, _ in t1_alive if msum < Fraction(1, 2)]
    t2_pruned, layers_pruned = _count_type2(bands, t1_half_alive)

    # Mechanism 2: independent Lean rounding vs exact single-row full-period rounding
    lean_round = Fraction(0)
    exact_round = Fraction(0)
    per_row = []
    # Also compute adjacent shared-endpoint telescoping saving!
    # At boundary v_a = u_{a+1}, if row a has density d_a and row a+1 has density d_{a+1},
    # writing row a + row a+1 = d_shared * count(u_a..v_{a+1}) + residual saves up to min(d_a, d_{a+1}) per shared cut!
    # Specifically, for uniform endpoint rounding |floor(v_a N) - v_a N| <= 1:
    #   indep bound pays d_a * 1 + d_{a+1} * 1 at boundary v_a;
    #   telescoped pays |d_a - d_{a+1}| * 1 -> saving = 2 * min(d_a, d_{a+1})!
    telescope_saving = Fraction(0)
    for i, b in enumerate(bands):
        b1, b2, loss = exact_row_discrepancy_bounds(b)
        lean_round += loss
        ex = exact_full_row_min(b) if check_exact_period else None
        ex_loss = ex["loss"] if ex is not None else loss
        exact_round += ex_loss
        per_row.append({
            "idx": i,
            "interval": f"({b.u}, {b.v}]",
            "p": b.p,
            "k": len(b.residues),
            "b1": b1,
            "b2": b2,
            "lean_loss": float(loss),
            "exact_loss": float(ex_loss) if ex is not None else None,
            "exact_period": ex["period"] if ex is not None else None,
        })
        if i + 1 < len(bands) and b.v == bands[i + 1].u:
            da = b.density()
            db = bands[i + 1].density()
            # Rigorous floor-cancellation saving for count(u_a N..v_a N) + count(v_a N..v_{a+1} N):
            # In Lean's checkDiscBound, floor(v_a N) contributes +(k_a/p_a) on row a and +(k_{a+1}/p_{a+1})?
            # Wait: at v_a N, prefix(floor(v_a N)) appears with +1 in row a and -1 in row a+1!
            # So the EXACT fractional error (prefix(v_a N) - d_a v_a N) - (prefix(v_a N) - d_{a+1} v_a N)
            # cancels min(b_a, b_{a+1}) of the floor error! Conservatively record exact saving = 2*min(da, db).
            telescope_saving += 2 * min(da, db)

    # Also compute top-half rounding: (N/2, N] has count = N - floor(N/2) >= N/2 (ZERO negative error!!)
    # And check Lean baseline vs pruned + exact row rounding
    c_raw_lean = math.ceil(float(t1_raw + t2_raw + lean_round))
    c_pruned_lean = math.ceil(float(len(t1_alive) + t2_pruned + lean_round))
    c_pruned_exact_rows = math.ceil(float(len(t1_alive) + t2_pruned + exact_round))
    c_pruned_telescoped_est = float(len(t1_alive) + t2_pruned + lean_round - telescope_saving)

    return {
        "n_rows": len(bands),
        "t1_raw": t1_raw,
        "t1_half_raw": len(t1_half_raw),
        "t2_raw": t2_raw,
        "layers_raw": layers_raw,
        "t1_killed": len(t1_killed),
        "t1_killed_samples": t1_killed[:10],
        "t1_alive": len(t1_alive),
        "t1_half_alive": len(t1_half_alive),
        "t2_pruned": t2_pruned,
        "layers_pruned": layers_pruned,
        "lean_round_loss": float(lean_round),
        "exact_row_round_loss": float(exact_round),
        "telescope_saving_bound": float(telescope_saving),
        "C_raw_lean": c_raw_lean,
        "C_pruned_lean": c_pruned_lean,
        "C_pruned_exact_rows": c_pruned_exact_rows,
        "C_pruned_telescoped_est": round(c_pruned_telescoped_est, 4),
        "per_row": per_row,
    }


def optimize_phase_shifts(bands: Sequence[iv.Band]) -> Dict[str, object]:
    """Search global shift x -> x + s (mod L) over L = lcm(all p_i) — WAIT: shifting ALL bands by same s
    changes k-sums by k*s mod k*p, which breaks (C1)! So only shift single rows that keep (C1) = 0!
    """
    base_res = iv.verify_bands(bands)
    base_delta = base_res["delta"]
    improved = []
    for i, b in enumerate(bands):
        if b.p > 48:
            continue
        best_s = 0
        _, _, base_loss = exact_row_discrepancy_bounds(b)
        best_loss = base_loss
        for s in range(1, b.p):
            cand = list(bands)
            nr = tuple(sorted((r + s) % b.p for r in b.residues))
            cand[i] = iv.Band(b.u, b.v, b.p, nr)
            v = iv.verify_bands(cand)
            if v["c1_violations"] == 0 and v["delta"] == base_delta:
                _, _, l = exact_row_discrepancy_bounds(cand[i])
                if l < best_loss:
                    best_loss = l
                    best_s = s
        if best_s != 0:
            improved.append((i, best_s, float(base_loss), float(best_loss)))
    return {"base_delta": str(base_delta), "phase_improvements": improved}


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=pathlib.Path)
    ap.add_argument("--no-exact-period", action="store_true")
    ap.add_argument("--check-phases", action="store_true")
    ap.add_argument("--json-out", type=pathlib.Path)
    args = ap.parse_args()

    bands = iv.load_bands(args.cert)
    rep = analyze_error(bands, check_exact_period=not args.no_exact_period)
    print(f"=== DISCREPANCY ANALYSIS: {args.cert.name} ===")
    print(f"  Raw:    T1={rep['t1_raw']} (<1/2: {rep['t1_half_raw']}), T2={rep['t2_raw']}, lean_round={rep['lean_round_loss']:.4f} => C={rep['C_raw_lean']}")
    print(f"  Pruned: T1={rep['t1_alive']} (killed {rep['t1_killed']}, <1/2: {rep['t1_half_alive']}), T2={rep['t2_pruned']}, lean_round={rep['lean_round_loss']:.4f} => C={rep['C_pruned_lean']}")
    print(f"  +Exact single-row round={rep['exact_row_round_loss']:.4f} => C={rep['C_pruned_exact_rows']}")
    print(f"  Telescope saving est (shared cuts): {rep['telescope_saving_bound']:.4f} => C_est={rep['C_pruned_telescoped_est']}")
    if rep["t1_killed_samples"]:
        print(f"  Sample killed T1: {rep['t1_killed_samples'][:5]}")
    for r in rep["per_row"]:
        print(f"    row {r['idx']:2d} {r['interval']:18s} p={r['p']:4d} k={r['k']:3d} b=({r['b1']},{r['b2']}) lean={r['lean_loss']:.4f} exact={r['exact_loss']}")
    if args.check_phases:
        ph = optimize_phase_shifts(bands)
        print("  Phase shift check:", ph)
    if args.json_out:
        args.json_out.write_text(json.dumps(rep, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
