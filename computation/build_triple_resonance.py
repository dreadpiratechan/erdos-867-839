"""Reproducible first-principles builder for the Triple-Resonance Erdős #867/#839 champion (v3.0.0).

Constructs the 11-band Triple-Resonance partition achieving:
  delta = 166729/302400 ≈ 0.551352513228
  - beats c15d (166379/302400) by +350/302400 = +5/4320 ≈ +0.001157407407
  - beats Lores (1380992183/2508226560) by +0.000767408587
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction
from typing import List, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import exact_eval as ee
import verify_interval as vi

DATA_DIR = HERE / "data"
C15D_PATH = DATA_DIR / "c15d_min.json"
OUT_PATH = DATA_DIR / "tr_166729_302400.json"


def reduce_period(p: int, res: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
    rset = set(res)
    for d in range(1, p + 1):
        if p % d == 0:
            sd = {x % d for x in rset}
            if len(sd) * (p // d) == len(rset):
                return d, tuple(sorted(sd))
    return p, tuple(sorted(rset))


def solve_b4_karp_lp(
    b0_p: int,
    b0_r: Tuple[int, ...],
    b2l_p: int,
    b2l_r: Tuple[int, ...],
    max_step: int = 24,
) -> Tuple[int, Tuple[int, ...], float]:
    """Exact all-periods Karp LP for B4 = (1/4, 4/15] avoiding 2*B0, targeting 3*B2_left U 4*B0, T_3 in 0m3."""
    t2_b0 = set(ee.window_sums_mod(b0_r, b0_p, 2, 2 * b0_p))
    t4_b0 = set(ee.window_sums_mod(b0_r, b0_p, 4, 4 * b0_p))
    t3_b2l = set(ee.window_sums_mod(b2l_r, b2l_p, 3, 3 * b2l_p))

    M = math.lcm(3 * b2l_p, 4 * b0_p)
    g = math.gcd(2 * b0_p, M)
    bad = {x % g for x in t2_b0}
    target = {x for x in range(M) if (x % (3 * b2l_p)) in t3_b2l or (x % (4 * b0_p)) in t4_b0}

    valid_r = [r for r in range(M) if (r % g) not in bad]
    states = [(c, r) for c in range(3) for r in valid_r]
    sid = {st: i for i, st in enumerate(states)}

    eu: List[int] = []
    ev: List[int] = []
    estep: List[int] = []
    eprof: List[int] = []
    for u, (c_prev, r0) in enumerate(states):
        c0 = r0 % 3
        for d in range(1, max_step + 1):
            r1 = (r0 + d) % M
            if (r1 % g) in bad:
                continue
            s2 = (r0 + r1) % M
            s3 = (c_prev + c0 + r1) % 3
            prof = 1 - (0 if s2 in target else 1) - (0 if s3 == 0 else 1)
            if prof < 0:
                continue
            eu.append(u)
            ev.append(sid[(c0, r1)])
            estep.append(d)
            eprof.append(prof)

    A = lil_matrix((len(states) + 1, len(eu)), dtype=float)
    for e in range(len(eu)):
        A[eu[e], e] += 1.0
        A[ev[e], e] -= 1.0
        A[len(states), e] = estep[e]
    b = np.zeros(len(states) + 1, dtype=float)
    b[len(states)] = 1.0

    res = linprog(-np.array(eprof, dtype=float), A_eq=A.tocsc(), b_eq=b, bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"B4 Karp LP failed: {res.message}")

    f = res.x
    adj = {}
    for e in range(len(eu)):
        if f[e] > 1e-9:
            adj.setdefault(eu[e], []).append((ev[e], estep[e], f[e]))
    cur = next(iter(adj))
    vis = {}
    path = []
    while cur not in vis:
        vis[cur] = len(path)
        nxt = max(adj[cur], key=lambda t: t[2])
        path.append((cur, nxt[0], nxt[1]))
        cur = nxt[0]
    cyc = path[vis[cur]:]
    tot_s = sum(t[2] for t in cyc)
    cx = states[cyc[0][0]][1]
    seq = []
    for _, _, step in cyc:
        cx += step
        seq.append(cx)
    p4, r4 = reduce_period(tot_s, tuple(sorted(x % tot_s for x in seq)))
    return p4, r4, float(-res.fun)


def build_champion() -> Tuple[List[ee.Row], float]:
    c15d = ee.load_rows(C15D_PATH)
    b0_p, b0_r = 24, (0, 3, 6, 9, 12, 15, 21)
    b1d_p, b1d_r = 24, (4, 8, 13, 14, 16, 23)
    b2l_p, b2l_r = 36, (1, 2, 7, 8, 16, 17, 22, 23, 28, 32)
    b4_p, b4_r, b4_lp_val = solve_b4_karp_lp(b0_p, b0_r, b2l_p, b2l_r, max_step=24)

    rows: List[ee.Row] = [
        (Fraction(1, 8), Fraction(2, 15), b0_p, b0_r),
        (Fraction(2, 15), Fraction(4, 25), 12, (0, 6, 9)),
        (Fraction(4, 25), Fraction(1, 6), b1d_p, b1d_r),
        (Fraction(1, 6), Fraction(8, 45), b2l_p, b2l_r),
        (Fraction(8, 45), Fraction(1, 5), 24, c15d[2][3]),
        c15d[3],
        (Fraction(1, 4), Fraction(4, 15), b4_p, b4_r),
        c15d[5],
        c15d[6],
        c15d[7],
        c15d[8],
    ]
    return rows, b4_lp_val


def main() -> None:
    rows, b4_lp_val = build_champion()
    ev = ee.evaluate_rows(rows)
    assert ev["delta"] == "166729/302400", f"unexpected delta {ev['delta']}"
    assert ev["c1_violations"] == 0
    assert ev["beats_lores"] is True
    vr = vi.verify_rows(rows)
    assert vr["delta"] == "166729/302400" and vr["c1_violations"] == 0
    print(f"VERIFIED REPRODUCTION: delta={ev['delta']} ({ev['delta_float']:.12f}), b4_lp={b4_lp_val:.6f}, c1_violations=0")


if __name__ == "__main__":
    main()
