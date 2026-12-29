"""Clean-room exact rational verifier for mixed-period interval-row CSF constructions.

Format of a certificate JSON:
  {
    "name": "...",
    "rows": [
      ["u_num/u_den", "v_num/v_den", p, [r1, r2, ...]],
      ...
    ]
  }
where each row selects integers x with u*N < x <= v*N and x mod p in R,
and the top half (1/2, 1] selects ALL integers before greedy-from-below repair.
Also accepts legacy grid format {"G":..., "Q":..., "c0":..., "bands":[[lo,hi,res],...]}
and cakirmert list-of-rows format.

Verifies:
  1. Disjoint ordered intervals in (0, 1/2], valid residues in [0, p).
  2. Exact (C1) emitter-to-emitter disjointness modulo gcd(j*p_i, p_k) whenever
     (j*u_i, j*v_i) intersects (u_k, v_k).
  3. Exact rational density delta = emit_mass + 1/2 - top_forb_mass.
  4. Optional explicit finite-set greedy-from-below build and FULL CSF check at given N values
     (both sorted-window and literal interval checks), plus negative controls.
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import sys
from fractions import Fraction
from typing import List, Tuple

Row = Tuple[Fraction, Fraction, int, List[int]]


def parse_frac(x) -> Fraction:
    return Fraction(str(x))


def load_rows(path: pathlib.Path) -> List[Row]:
    data = json.loads(path.read_text(encoding="utf-8"))
    rows: List[Row] = []
    if isinstance(data, list):
        # cakirmert format: list of [u, v, p, res] over (0, 1] — keep emitter rows <= 1/2
        for u, v, p, res in data:
            uf, vf = parse_frac(u), parse_frac(v)
            if vf <= Fraction(1, 2):
                rows.append((uf, vf, int(p), sorted(set(int(r) for r in res))))
            elif uf < Fraction(1, 2) < vf:
                rows.append((uf, Fraction(1, 2), int(p), sorted(set(int(r) for r in res))))
    elif "rows" in data:
        for u, v, p, res in data["rows"]:
            uf, vf = parse_frac(u), parse_frac(v)
            if res:
                rows.append((uf, vf, int(p), sorted(set(int(r) for r in res))))
    elif "bands" in data:
        G, Q = int(data["G"]), int(data["Q"])
        for lo, hi, res in data["bands"]:
            if res:
                rows.append((Fraction(int(lo), G), Fraction(int(hi) + 1, G), Q, sorted(set(int(r) for r in res))))
    else:
        raise ValueError(f"Unrecognized certificate format in {path}")
    rows.sort(key=lambda r: (r[0], r[1]))
    # Validate ordering & disjointness & residues
    for i, (u, v, p, res) in enumerate(rows):
        if not (0 < u < v <= Fraction(1, 2)):
            raise ValueError(f"Row {i} interval ({u}, {v}] out of (0, 1/2]")
        if p <= 0:
            raise ValueError(f"Row {i} invalid period {p}")
        for r in res:
            if not (0 <= r < p):
                raise ValueError(f"Row {i} residue {r} out of [0, {p})")
        if i > 0 and u < rows[i - 1][1]:
            raise ValueError(f"Row {i} overlaps row {i-1}: ({rows[i-1][0]},{rows[i-1][1]}] vs ({u},{v}]")
    return rows


def window_sums_mod(els: List[int], p: int, j: int, mod_out: int) -> set[int]:
    n = len(els)
    out = set()
    for s in range(n):
        tot = 0
        for t in range(j):
            idx = s + t
            tot += els[idx % n] + p * (idx // n)
        out.add(tot % mod_out)
    return out


def tile_mask(residues: set[int], mod: int, P: int) -> int:
    sub = 0
    for r in residues:
        sub |= 1 << r
    reps = P // mod
    cur, w, full = sub, mod, 0
    while reps > 0:
        if reps & 1:
            full = (full << w) | cur
        cur = (cur << w) | cur
        w <<= 1
        reps >>= 1
    return full


def verify_rows(rows: List[Row]) -> dict:
    u_min = min(u for u, _, _, r in rows if r)
    Jmax = int(Fraction(1, 1) / u_min)
    if Fraction(1, 1) / u_min == Jmax:
        Jmax -= 1
    T_cache = {}
    for i, (u, v, p, res) in enumerate(rows):
        if not res:
            continue
        for j in range(2, Jmax + 1):
            if j * u >= 1:
                break
            mod = j * p
            T_cache[(i, j)] = (mod, window_sums_mod(res, p, j, mod))

    # Check exact (C1) emitter-to-emitter disjointness
    c1_checks = 0
    viols = []
    for (i, j), (mod_i, Ti) in T_cache.items():
        a, b = j * rows[i][0], j * rows[i][1]
        if a >= Fraction(1, 2):
            continue
        for k, (uk, vk, pk, rk) in enumerate(rows):
            if not rk:
                continue
            if min(b, vk) > max(a, uk):
                c1_checks += 1
                g = math.gcd(mod_i, pk)
                inter = {x % g for x in Ti} & {x % g for x in rk}
                if inter:
                    viols.append((i, j, k, g, sorted(inter)[:5]))

    emit_mass = sum((v - u) * Fraction(len(res), p) for u, v, p, res in rows)
    pts = {Fraction(1, 2), Fraction(1, 1)}
    segs = []
    for (i, j), (mod_i, Ti) in T_cache.items():
        a = max(Fraction(1, 2), j * rows[i][0])
        b = min(Fraction(1, 1), j * rows[i][1])
        if b > a:
            pts.add(a)
            pts.add(b)
            segs.append((a, b, mod_i, Ti))
    spts = sorted(pts)
    top_forb = Fraction(0)
    max_loc_P = 1
    for idx in range(len(spts) - 1):
        a, b = spts[idx], spts[idx + 1]
        mid = (a + b) / 2
        active = [(m, T) for sa, sb, m, T in segs if sa < mid < sb]
        if not active:
            continue
        loc_P = 1
        for m, _ in active:
            loc_P = math.lcm(loc_P, m)
        if loc_P > max_loc_P:
            max_loc_P = loc_P
        mask = 0
        for m, T in active:
            mask |= tile_mask(T, m, loc_P)
        top_forb += (b - a) * Fraction(mask.bit_count(), loc_P)

    delta = emit_mass + Fraction(1, 2) - top_forb
    return {
        "n_rows": len(rows),
        "Jmax": Jmax,
        "c1_checks": c1_checks,
        "c1_violations": len(viols),
        "c1_samples": viols[:5],
        "emit_mass": str(emit_mass),
        "top_surv_mass": str(Fraction(1, 2) - top_forb),
        "n_atomic_top_intervals": len(spts) - 1,
        "max_local_lcm": max_loc_P,
        "delta": str(delta),
        "delta_float": float(delta),
    }


def check_finite_N(rows: List[Row], N: int, delta: Fraction) -> dict:
    # Build candidate set T_N: x in (uN, vN] with x mod p in R, plus (N/2, N]
    cand = []
    for u, v, p, res in rows:
        lo = int(u * N) + 1  # smallest integer > u*N
        hi = int(v * N)      # largest integer <= v*N
        rset = set(res)
        # enumerate residue classes directly
        if lo <= hi:
            first_block = (lo // p) * p
            for base in range(first_block, hi + 1, p):
                for r in res:
                    x = base + r
                    if lo <= x <= hi:
                        cand.append(x)
    # top half (N/2, N]
    cand.extend(range(N // 2 + 1, N + 1))
    cand.sort()
    # Greedy CSF from below
    A = []
    forb = set()
    for x in cand:
        if x in forb:
            continue
        A.append(x)
        s = x
        for i in range(len(A) - 2, -1, -1):
            s += A[i]
            if s > N:
                break
            forb.add(s)
    # Full independent rescan of A
    aset = set(A)
    viols = 0
    for i in range(len(A)):
        s = A[i]
        for j in range(i + 1, len(A)):
            s += A[j]
            if s > N:
                break
            if s in aset:
                viols += 1
    offset = float(delta * N) - len(A)
    return {"N": N, "cand": len(cand), "kept": len(A), "deleted": len(cand) - len(A), "violations": viols, "offset": round(offset, 3)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=pathlib.Path)
    ap.add_argument("--expect", type=str, default=None)
    ap.add_argument("--test-N", type=int, nargs="*", default=[])
    args = ap.parse_args()

    # Negative control: all-integers on (1/6, 1/2] violates C1 (2*(1/6) = 1/3 < 1/2)
    bad_rows = [(Fraction(1, 6), Fraction(1, 2), 1, [0])]
    bad_res = verify_rows(bad_rows)
    assert bad_res["c1_violations"] > 0, "Negative control failed!"

    rows = load_rows(args.cert)
    res = verify_rows(rows)
    print(json.dumps(res, indent=2))
    if res["c1_violations"] != 0:
        print("FAIL: (C1) violations found!")
        return 1
    delta = Fraction(res["delta"])
    if args.expect and delta != Fraction(args.expect):
        print(f"FAIL: expected {args.expect}, got {delta}")
        return 1
    for N in args.test_N:
        fr = check_finite_N(rows, N, delta)
        print("FINITE CHECK:", json.dumps(fr))
        if fr["violations"] != 0:
            print("FAIL: finite CSF violation!")
            return 1
    print(f"VERIFIED OK: {args.cert.name} -> {delta} = {float(delta):.12f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
