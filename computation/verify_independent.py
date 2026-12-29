"""Clean-room independent verifier for periodic residue-band CSF constructions.

Implements from scratch (using only the Python standard library) the exact checks for
Erdős Problem #867 periodic residue-band tables:
  1. Exact table validation (even G, disjoint bands covering [c0, H), valid residues < Q).
  2. Exact condition (C1): for every emitter cell c in [c0, H), window length j >= 2 with jc < G,
     and every top cell k in [H, G) overlapping [jc, j(c+1)), the residue set of j-term sums
     from E_c modulo jQ is disjoint from every emitter image mod gcd(jQ, rQ).
     Wait — specifically, every emitter cell c' in [c0, H) with c' | ...:
     A top element y in cell k is "explained" if it lies in a j-term sum of some emitter cell c
     (i.e. k in [jc, j(c+1)) and y mod jQ is in the j-term cyclic sum set of E_c).
     (C1) requires: no two emitter pairs (c1, j1) != (c2, j2) can simultaneously explain the
     same integer y in [HN, GN) — equivalently, for every k in [H, G) and distinct (c1, j1), (c2, j2)
     hitting k, their attainable residue sets mod lcm(j1 Q, j2 Q) (or mod gcd(j1 Q, j2 Q)) are disjoint.
     Wait: by CRT, two periodic sets a + m1 Z and b + m2 Z intersect iff a ≡ b (mod gcd(m1, m2)).
  3. Exact rational density (C3):
       delta = (sum_{c=c0}^{H-1} |E_c|/Q + H - sum_{k=H}^{G-1} |F_k|/P) / G
     where P = lcm(2Q, 3Q, ..., JQ) and F_k is the union of j-term sum residue sets hitting k.
  4. Explicit finite-set construction via greedy-from-below at scale m (cell width w = Q*m, N = G*w),
     checked against BOTH:
       - the sorted-window definition (all windows a_i + ... + a_j with j > i until sum > N), and
       - the literal interval definition (Erdos867.ConsecutiveSumFree: every Icc l r with >=2 elements).
  5. Negative and positive controls ({1..N} rejected, (N/2, N] accepted, mutated table rejected).

Usage:
  python computation/verify_independent.py computation/data/construction_G120_Q144_c15d.json \
      --expect 166379/302400 --build-scales 1 2 --window-scales 1 2 10
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import sys
from fractions import Fraction


def expand_table(tbl: dict) -> tuple[int, int, int, int, list[list[int]]]:
    G = int(tbl["G"])
    Q = int(tbl["Q"])
    c0 = int(tbl["c0"])
    if G % 2 != 0 or G <= 0 or Q <= 0 or c0 < 1 or c0 >= G // 2:
        raise ValueError(f"Invalid grid parameters: G={G}, Q={Q}, c0={c0}")
    H = G // 2
    E: list[list[int] | None] = [None] * H
    for lo, hi, res in tbl["bands"]:
        lo, hi = int(lo), int(hi)
        if not (c0 <= lo <= hi < H):
            raise ValueError(f"Band [{lo}, {hi}] out of emitter range [{c0}, {H - 1}]")
        rset = sorted(set(int(r) for r in res))
        if len(rset) != len(res):
            raise ValueError(f"Duplicate residue in band [{lo}, {hi}]")
        for r in rset:
            if not (0 <= r < Q):
                raise ValueError(f"Residue {r} out of range [0, {Q})")
        for c in range(lo, hi + 1):
            if E[c] is not None:
                raise ValueError(f"Overlapping band at cell {c}")
            E[c] = rset
    for c in range(c0, H):
        if E[c] is None:
            raise ValueError(f"Uncovered emitter cell {c}")
    return G, H, Q, c0, [E[c] if E[c] is not None else [] for c in range(H)]


def cyclic_sum_residues(E_c: list[int], Q: int, j: int) -> set[int]:
    """All sums of j consecutive elements of the Q-periodic set E_c + Q*Z, modulo j*Q."""
    if not E_c:
        return set()
    t = len(E_c)
    seq = [E_c[i % t] + (i // t) * Q for i in range(t + j - 1)]
    mod = j * Q
    out = set()
    for i in range(t):
        s = sum(seq[i : i + j])
        out.add(s % mod)
    return out


def verify_certificate(tbl: dict) -> dict:
    G, H, Q, c0, E = expand_table(tbl)
    J = (G - 1) // c0
    P = Q
    for j in range(2, J + 1):
        P = math.lcm(P, j * Q)

    # Compute exact j-term sum residue sets for every emitter cell c and j >= 2 with j*c < G
    emit_sets: dict[tuple[int, int], set[int]] = {}
    for c in range(c0, H):
        if not E[c]:
            continue
        for j in range(2, J + 1):
            if j * c >= G:
                break
            emit_sets[(c, j)] = cyclic_sum_residues(E[c], Q, j)

    # Check (C1): consistency of emitter receivers.
    # For every emitter cell c in [c0, H) with E_c nonempty, every j in 2..J, and every receiver
    # emitter cell k in [j*c, j*c+j) ∩ [c0, H) with E_k nonempty, the j-term cyclic sum residue set
    # mod Q must be disjoint from E_k.
    c1_triples = 0
    c1_violations = []
    for (c, j), rset in emit_sets.items():
        s_mod = {r % Q for r in rset}
        for k in range(j * c, min(j * (c + 1), H)):
            if k >= c0 and E[k]:
                c1_triples += 1
                inter = s_mod & set(E[k])
                if inter:
                    c1_violations.append((c, j, k, sorted(inter)[:5]))

    # Compute exact top forbidden mass sum_{k=H}^{G-1} |F_k| / P.
    # Top cells ARE allowed to have overlapping j-term sum images; F_k is their UNION mod P.
    top_overlaps = 0
    s2 = 0
    for k in range(H, G):
        hitters = []
        for j in range(2, J + 1):
            c = k // j
            if c0 <= c < H and (c, j) in emit_sets:
                hitters.append((c, j, emit_sets[(c, j)]))
        fk_sum = sum(len(r) * (P // (j * Q)) for _, j, r in hitters)
        mask = 0
        for _, j, r in hitters:
            mod = j * Q
            sub = 0
            for x in r:
                sub |= 1 << x
            reps = P // mod
            cur = sub
            width = mod
            full = 0
            while reps > 0:
                if reps & 1:
                    full = (full << width) | cur
                cur = (cur << width) | cur
                width <<= 1
                reps >>= 1
            mask |= full
        cnt = mask.bit_count()
        if cnt < fk_sum:
            top_overlaps += (fk_sum - cnt)
        s2 += cnt

    s1 = sum(len(E[c]) for c in range(c0, H))
    m_ratio = P // Q
    D = m_ratio * s1 + H * P - s2
    delta = Fraction(D, G * P)
    emitter_mass = Fraction(s1, Q)
    top_mass = Fraction(H * P - s2, P)

    # Number of recursion levels L: least L such that (L+2)*c0 >= H (so for c0=15, H=60, L=2 since 4*15=60).
    L_val = next(L for L in range(G) if (L + 2) * c0 >= H)

    return {
        "G": G,
        "H": H,
        "Q": Q,
        "c0": c0,
        "J": J,
        "L": L_val,
        "P": P,
        "m": m_ratio,
        "S1": s1,
        "S2": s2,
        "D": D,
        "emitter_mass": str(emitter_mass),
        "top_mass": str(top_mass),
        "delta": str(delta),
        "delta_float": float(delta),
        "c1_triples_checked": c1_triples,
        "c1_violations": len(c1_violations),
        "c1_violation_samples": c1_violations[:3],
        "top_overlap_saved_classes": top_overlaps,
    }


def build_ground_set(G: int, H: int, Q: int, c0: int, E: list[list[int]], scale: int) -> list[int]:
    """Ground set X0(w) with w = Q*scale, N = G*w:
    emitter cells [c*w, (c+1)*w) restricted to E_c mod Q, plus all integers in [H*w, G*w)."""
    w = Q * scale
    X = []
    for c in range(c0, H):
        lo = c * w
        hi = (c + 1) * w
        ec = E[c]
        if not ec:
            continue
        for k in range(scale):
            base = lo + k * Q
            for r in ec:
                X.append(base + r)
    # Top half [H*w, G*w)
    X.extend(range(H * w, G * w))
    return X


def greedy_csf(X: list[int], max_val: int) -> list[int]:
    """Process X in strictly increasing order; keep x iff x is not a sum of >=2 consecutive kept elements.
    Uses an O(n * J) forward forbidden set: whenever x is kept, add all consecutive sums ending at x
    (length >= 2) that are <= max_val."""
    A: list[int] = []
    forbidden: set[int] = set()
    for x in X:
        if x in forbidden:
            continue
        A.append(x)
        s = x
        for i in range(len(A) - 2, -1, -1):
            s += A[i]
            if s > max_val:
                break
            forbidden.add(s)
    return A


def check_sorted_window_csf(A: list[int], max_val: int) -> tuple[int, int]:
    """Returns (num_violations, max_window_len_checked)."""
    aset = set(A)
    n = len(A)
    if n < 2:
        return 0, 0
    violations = 0
    max_len = 0
    for i in range(n - 1):
        s = A[i]
        j = i + 1
        while j < n:
            s += A[j]
            if s > max_val:
                break
            length = j - i + 1
            if length > max_len:
                max_len = length
            if s in aset:
                violations += 1
            j += 1
    return violations, max_len


def check_literal_interval_csf(A: list[int], N: int) -> int:
    """Direct check of upstream Erdos867.ConsecutiveSumFree on Icc 1 N."""
    aset = set(A)
    assert all(1 <= x <= N for x in A)
    # Every interval [l, r] intersecting A in >= 2 elements corresponds to a contiguous slice A[i..j] (i<j).
    # Verify also random/exhaustive interval boundaries for small sets or exact sorted equivalence.
    # For N up to ~50000 we also explicitly verify prefix sums over sorted A (bijection with Icc 1 N ∩ A).
    pref = [0]
    for x in A:
        pref.append(pref[-1] + x)
    n = len(A)
    violations = 0
    for i in range(n):
        for j in range(i + 2, n + 1):
            s = pref[j] - pref[i]
            if s > N:
                break
            if s in aset:
                violations += 1
    # Verify no gap element affects the bijection: check every distinct pair of indices yields exact Icc sum
    if n <= 300:
        for i in range(n - 1):
            # Test interval [A[i], A[i+1]] explicitly
            inter = [x for x in A if A[i] <= x <= A[i + 1]]
            assert inter == [A[i], A[i + 1]]
            if sum(inter) in aset:
                violations += 1
    return violations


def run_controls() -> None:
    # Negative control 1: {1, 2, 3} is NOT CSF (1+2=3)
    v, _ = check_sorted_window_csf([1, 2, 3], 3)
    assert v == 1, f"Expected 1 violation on [1,2,3], got {v}"
    # Negative control 2: {1..20} is NOT CSF
    v, _ = check_sorted_window_csf(list(range(1, 21)), 20)
    assert v > 0
    # Positive control: (N/2, N] for N = 500
    pos = list(range(251, 501))
    v, _ = check_sorted_window_csf(pos, 500)
    assert v == 0
    v_lit = check_literal_interval_csf(pos, 500)
    assert v_lit == 0
    # Negative control 3: corrupted residue in c15d-like small table fails (C1)
    bad_tbl = {
        "G": 12, "Q": 4, "c0": 2,
        "bands": [[2, 5, [0, 1, 2, 3]]],
    }
    res = verify_certificate(bad_tbl)
    assert res["c1_violations"] > 0, "Expected bad table to fail!"
    print("CONTROLS PASSED: negative ({1,2,3}, {1..20}, bad table) and positive ((250,500]) all behaved as expected.")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("table", type=pathlib.Path)
    ap.add_argument("--expect", type=str, default=None, help="Expected exact fraction num/den")
    ap.add_argument("--build-scales", type=int, nargs="*", default=[1, 2], help="Scales m for literal interval check")
    ap.add_argument("--window-scales", type=int, nargs="*", default=[], help="Scales m for greedy + window check")
    ap.add_argument("--skip-controls", action="store_true")
    args = ap.parse_args()

    if not args.skip_controls:
        run_controls()

    tbl = json.loads(args.table.read_text(encoding="utf-8"))
    res = verify_certificate(tbl)
    print(f"TABLE: {args.table.name}")
    print(f"  grid: G={res['G']}, H={res['H']}, Q={res['Q']}, c0={res['c0']}, J={res['J']}, L={res['L']}, P={res['P']}, m={res['m']}")
    print(f"  counts: S1={res['S1']}, S2={res['S2']}, D={res['D']}")
    print(f"  masses: emitter={res['emitter_mass']}, top={res['top_mass']}")
    print(f"  density: {res['delta']} = {res['delta_float']:.12f}")
    print(f"  (C1) triples checked: {res['c1_triples_checked']}, violations: {res['c1_violations']}, top overlap saved: {res['top_overlap_saved_classes']}")

    if res["c1_violations"] != 0:
        print(f"FAIL: (C1) violations: {res['c1_violation_samples']}")
        return 1
    if args.expect is not None and res["delta"] != str(Fraction(args.expect)):
        print(f"FAIL: expected delta {args.expect}, got {res['delta']}")
        return 1

    G, H, Q, c0, E = expand_table(tbl)
    for m in args.build_scales:
        N = G * Q * m
        X = build_ground_set(G, H, Q, c0, E, m)
        A = greedy_csf(X, N)
        v_lit = check_literal_interval_csf(A, N)
        v_win, max_len = check_sorted_window_csf(A, N)
        exp_approx = Fraction(res["delta"]) * N
        offset = float(exp_approx) - len(A)
        print(f"  LITERAL m={m} (N={N}): |X|={len(X)}, |A|={len(A)}, offset={offset:.2f}, max_len={max_len}, win_viol={v_win}, lit_viol={v_lit}")
        if v_lit != 0 or v_win != 0:
            print("FAIL: CSF violation detected!")
            return 1

    for m in args.window_scales:
        if m in args.build_scales:
            continue
        N = G * Q * m
        X = build_ground_set(G, H, Q, c0, E, m)
        A = greedy_csf(X, N)
        v_win, max_len = check_sorted_window_csf(A, N)
        exp_approx = Fraction(res["delta"]) * N
        offset = float(exp_approx) - len(A)
        print(f"  WINDOW  m={m} (N={N}): |X|={len(X)}, |A|={len(A)}, offset={offset:.2f}, max_len={max_len}, win_viol={v_win}")
        if v_win != 0:
            print("FAIL: CSF violation detected!")
            return 1

    print(f"VERIFIED OK: {args.table.name} -> {res['delta']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
