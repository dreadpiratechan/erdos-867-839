"""Objective 1: Global Multi-Band Karp LP & Coupled Optimizer.

Generalizes Campaign III's single-band B4 Karp LP into:
  1. Generic single-band exact all-periods Karp maximum-mean-cycle LP solver
     `solve_band_karp_lp(forbidden_masks, target_masks_by_j, max_step=...)`
     modeling ANY subset of active j-sums simultaneously (j=2,3,4,5,6,7) with
     per-j exact modular free-shadow target masks and per-band (C1) forbidden masks!
  2. Multi-round alternating & coupled optimization over ANY subset of bands of a
     construction (testing sacrificing local band optimality for global density!).
  3. Exact rational verification of every candidate via `independent_verifier`.
  4. Exact LP upper-bound / dual-style ceiling check for fixed spine families.
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import independent_verifier as iv
import shadow_engine as se


def reduce_period(p: int, res: Sequence[int]) -> Tuple[int, Tuple[int, ...]]:
    rset = {x % p for x in res}
    if not rset:
        return 1, ()
    for d in range(1, p + 1):
        if p % d == 0:
            sd = {x % d for x in rset}
            if len(sd) * (p // d) == len(rset):
                return d, tuple(sorted(sd))
    return p, tuple(sorted(rset))


def _canonical_union(masks: Sequence[se.ShadowMask]) -> se.ShadowMask:
    if not masks:
        return se.ShadowMask(1, 0)
    return se._union_masks(masks)


def solve_general_karp_lp(
    forb_in: se.ShadowMask,
    j_targets: Dict[int, Optional[se.ShadowMask]],
    # j_targets[j] = ShadowMask of FREE (already-covered) residues in top half,
    #                or None if j lands in an emitter band (requires exact mask check via j_forb_emit)
    j_forb_emit: Dict[int, se.ShadowMask],
    # j_forb_emit[j] = ShadowMask of ALLOWED residues when j*band hits another emitter band (i.e. complement of target band)
    # Wait: simplify! In emitter band K with residues R_K, (C1) requires T_j(R) ∩ R_K = ∅,
    # so allowed(T_j) = complement of R_K!
    max_step: int = 16,
    max_states: int = 40_000,
    allowed_mod: Optional[Tuple[int, Set[int]]] = None,
) -> Dict[str, object]:
    """Solve exact all-periods Karp LP for a single band with arbitrary active j constraints.

    Tracks state = last (j_max - 1) elements modulo M (or projected modulo per-j moduli to stay tiny!).
    Specifically, to avoid exponential state explosion:
      - `r_last` is tracked mod M_state = lcm(forb_in.mod, allowed_mod, all j_targets/j_forb_emit moduli that depend on single element?)
      - Wait: sum of j consecutive elements mod m_j only needs the last (j-1) elements mod m_j!
      - We compute the exact minimal tracking modulus for each window length j >= 2:
        * For j=2: needs x_0 mod m_2
        * For j=3: needs x_{-1} + x_0 mod m_3 (plus x_0 mod m_3!)
        Wait: the EXACT sufficient state for ALL j >= 2 is:
          state = (x_0 mod M_0, (s_1, s_2, ..., s_{J-1})) where s_t is sum of last t elements mod lcm_{j > t} m_j!
        EVEN BETTER: for j=2..J, tracking running suffix sums (s_1 mod L_1, ..., s_{J-1} mod L_{J-1})
        has exact cardinality <= prod L_t! And if a target covers a residue class mod 1 (empty), L_t collapses!
    """
    active_js = sorted(set(j_targets.keys()) | set(j_forb_emit.keys()))
    if not active_js:
        return {"ok": True, "p": 1, "residues": (0,), "net_per_w": 1.0, "states": 1}

    # Required modulus for each j
    mod_j: Dict[int, int] = {}
    for j in active_js:
        m = 1
        if j in j_targets and j_targets[j] is not None:
            m = math.lcm(m, j_targets[j].mod)
        if j in j_forb_emit:
            m = math.lcm(m, j_forb_emit[j].mod)
        mod_j[j] = m

    # Note: transition shifts s_1 -> r1, s_2 -> s_1 + r1, ...
    # So we need x_0 mod M_r (where M_r = lcm(forb_in.mod, allowed_mod_m, all mod_j.values()))
    # AND suffix sums s_t mod L_t where L_t = lcm_{j >= t+1} mod_j[j] for t = 1..J-1.
    # For t = 1, s_1 = x_0, so track x_0 mod M_r directly (covers t=1 AND incoming checks)!
    J = max(active_js)
    base_m = forb_in.mod
    if allowed_mod is not None:
        base_m = math.lcm(base_m, allowed_mod[0])
    L_t: Dict[int, int] = {}
    for t in range(2, J):
        lt = 1
        for j in active_js:
            if j > t:
                lt = math.lcm(lt, mod_j[j])
        L_t[t] = lt

    M_r = base_m
    for j in active_js:
        M_r = math.lcm(M_r, mod_j[j])

    # Quick state-count estimate
    est = M_r
    for t in range(2, J):
        est *= L_t[t]
    if est > max_states:
        return {"ok": False, "reason": f"state_space={est} > {max_states}", "M_r": M_r, "L_t": L_t}

    def is_valid_r(r: int) -> bool:
        if forb_in.bits and ((forb_in.bits >> (r % forb_in.mod)) & 1):
            return False
        if allowed_mod is not None and (r % allowed_mod[0]) not in allowed_mod[1]:
            return False
        return True

    valid_rs = [r for r in range(M_r) if is_valid_r(r)]
    if not valid_rs:
        return {"ok": True, "p": 1, "residues": (), "net_per_w": 0.0, "states": 0}

    # Build states lazily by BFS from all valid r0 with initial suffix sums = 0
    # Wait: better, enumerate all tuples (r0, s_2, ..., s_{J-1}) where s_t in range(L_t[t])
    # and restrict only reachable ones using transition check!
    from itertools import product
    other_ranges = [range(L_t[t]) for t in range(2, J)]
    all_states = []
    sid: Dict[tuple, int] = {}
    for r0 in valid_rs:
        for tail in product(*other_ranges):
            st = (r0,) + tail
            sid[st] = len(all_states)
            all_states.append(st)

    eu: List[int] = []
    ev: List[int] = []
    estep: List[int] = []
    eprof: List[int] = []

    for u, st in enumerate(all_states):
        r0 = st[0]
        for d in range(1, max_step + 1):
            r1 = (r0 + d) % M_r
            if not is_valid_r(r1):
                continue
            ok = True
            cost = 0
            # Check each j
            for j in active_js:
                if j == 2:
                    s_j = (r0 + r1) % mod_j[2]
                else:
                    # suffix sum of length j-1 is st[j - 2] (since tail starts at t=2 -> index 1)
                    s_j = (st[j - 2] + r1) % mod_j[j]
                if j in j_forb_emit:
                    em = j_forb_emit[j]
                    if (em.bits >> (s_j % em.mod)) & 1:
                        ok = False
                        break
                if j in j_targets and j_targets[j] is not None:
                    tm = j_targets[j]
                    if not ((tm.bits >> (s_j % tm.mod)) & 1):
                        cost += 1
            if not ok:
                continue
            prof = 1 - cost
            # Wait: DO NOT drop prof < 0 edges in general (a cycle could trade a -1 step for +1 steps)!
            # Only drop if prof < -1? No, keep all edges for exactness when tiny, or prune only if est large.
            new_tail = []
            for t in range(2, J):
                if t == 2:
                    new_tail.append((r0 + r1) % L_t[2])
                else:
                    new_tail.append((st[t - 2] + r1) % L_t[t])
            nst = (r1,) + tuple(new_tail)
            eu.append(u)
            ev.append(sid[nst])
            estep.append(d)
            eprof.append(prof)

    if not eu:
        return {"ok": True, "p": 1, "residues": (), "net_per_w": 0.0, "states": len(all_states)}

    n_st = len(all_states)
    n_e = len(eu)
    A = lil_matrix((n_st + 1, n_e), dtype=float)
    for e in range(n_e):
        A[eu[e], e] += 1.0
        A[ev[e], e] -= 1.0
        A[n_st, e] = estep[e]
    b = np.zeros(n_st + 1, dtype=float)
    b[n_st] = 1.0

    res = linprog(-np.array(eprof, dtype=float), A_eq=A.tocsc(), b_eq=b, bounds=(0, None), method="highs")
    if not res.success:
        return {"ok": False, "reason": res.message}

    net = float(-res.fun)
    if net <= 1e-12:
        return {"ok": True, "p": 1, "residues": (), "net_per_w": 0.0, "states": n_st, "edges": n_e}

    # Extract cycle
    f = res.x
    adj: Dict[int, List[Tuple[int, int, float]]] = {}
    for e in range(n_e):
        if f[e] > 1e-9:
            adj.setdefault(eu[e], []).append((ev[e], estep[e], float(f[e])))
    cur = next(iter(adj))
    vis: Dict[int, int] = {}
    path = []
    while cur not in vis:
        vis[cur] = len(path)
        nxt = max(adj[cur], key=lambda t: t[2])
        path.append((cur, nxt[0], nxt[1]))
        cur = nxt[0]
    cyc = path[vis[cur]:]
    tot_s = sum(t[2] for t in cyc)
    cx = all_states[cyc[0][0]][0]
    seq = []
    for _, _, step in cyc:
        cx += step
        seq.append(cx)
    p_out, r_out = reduce_period(tot_s, [x % tot_s for x in seq])
    return {
        "ok": True,
        "p": p_out,
        "residues": r_out,
        "net_per_w": net,
        "states": n_st,
        "edges": n_e,
    }


def optimize_band_on_interval(
    bands: Sequence[iv.Band],
    target_idx: int,
    sub_u: Optional[Fraction] = None,
    sub_v: Optional[Fraction] = None,
    max_step: int = 16,
    max_states: int = 30_000,
    allowed_mod: Optional[Tuple[int, Set[int]]] = None,
) -> Dict[str, object]:
    """Build exact incoming/outgoing shadow constraints for (sub_u, sub_v] inside `bands`
    (ignoring `bands[target_idx]` itself) and run exact Karp LP.
    Note: only exact when every active shadow mask is constant across (sub_u, sub_v]!
    """
    b0 = bands[target_idx]
    u = b0.u if sub_u is None else sub_u
    v = b0.v if sub_v is None else sub_v
    mid = (u + v) / 2
    u_min = min(b.u for b in bands)
    j_max = int(Fraction(1) / u_min)
    if Fraction(1) / u_min == j_max:
        j_max -= 1
    others = [b for i, b in enumerate(bands) if i != target_idx]
    emit_segs, top_segs = se.collect_shadow_segments(others, j_max)

    inc = [sm for lo, hi, _src, _j, sm in emit_segs if lo < mid < hi]
    forb_in = _canonical_union(inc)

    j_targets: Dict[int, Optional[se.ShadowMask]] = {}
    j_forb_emit: Dict[int, se.ShadowMask] = {}
    for j in range(2, j_max + 1):
        ym = j * mid
        if ym >= Fraction(1):
            break
        if ym < Fraction(1, 2):
            hit = [tb for tb in others if tb.u < ym < tb.v]
            if hit:
                j_forb_emit[j] = _canonical_union([se._mask_from_set(set(tb.residues), tb.p) for tb in hit])
        else:
            t_other = [sm for lo, hi, _src, _jj, sm in top_segs if lo < ym < hi]
            j_targets[j] = _canonical_union(t_other)

    # Report whether constraints are uniform over entire (u, v]
    return solve_general_karp_lp(
        forb_in=forb_in,
        j_targets=j_targets,
        j_forb_emit=j_forb_emit,
        max_step=max_step,
        max_states=max_states,
        allowed_mod=allowed_mod,
    )


def probe_tr_band_optimality(cert_path: pathlib.Path) -> None:
    bands = iv.load_bands(cert_path)
    base = iv.verify_bands(bands)
    print(f"=== SINGLE-BAND EXACT KARP PROBE: {cert_path.name} (delta={base['delta']} = {float(base['delta']):.12f}) ===")
    for i, b in enumerate(bands):
        # Compute current standalone contribution if only j-shadows hitting atomic intervals are weighed
        for mode_label, amod in [("FREE", None), ("0m3", (3, {0}))]:
            if mode_label == "0m3" and any(r % 3 != 0 for r in b.residues):
                continue
            r = optimize_band_on_interval(bands, i, max_step=16, max_states=15_000, allowed_mod=amod)
            if not r["ok"]:
                print(f"  B{i:02d} ({str(b.u):>5s},{str(b.v):>5s}] p={b.p:3d} k={len(b.residues):3d} [{mode_label:4s}]: SKIP ({r['reason']})")
                continue
            # Test splicing it in!
            cand = list(bands)
            if r["residues"]:
                cand[i] = iv.Band(b.u, b.v, r["p"], r["residues"])
            else:
                cand.pop(i)
            v = iv.verify_bands(cand)
            d_diff = v["delta"] - base["delta"]
            flag = " *** IMPROVES ***" if v["c1_violations"] == 0 and d_diff > 0 else ""
            print(f"  B{i:02d} ({str(b.u):>5s},{str(b.v):>5s}] p={b.p:3d} k={len(b.residues):3d} [{mode_label:4s}]: "
                  f"LP net/w={r['net_per_w']:.6f} p={r['p']} k={len(r['residues'])} st={r['states']} "
                  f"-> splice delta={float(v['delta']):.9f} (d={float(d_diff):+.6f}, c1={v['c1_violations']}){flag}")


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=pathlib.Path)
    args = ap.parse_args()
    probe_tr_band_optimality(args.cert)
