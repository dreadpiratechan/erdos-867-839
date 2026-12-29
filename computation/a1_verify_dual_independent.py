"""Standalone pure-stdlib (zero numpy, zero scipy, zero float64, zero host paths) verifier for
exact_dual_b7free_m6.json (u_0 = 1/6, B7 FREE ({B3, B8}), m=12 K=3 + m=4,3,6 j<=5).

Usage:
  python a1_verify_dual_independent.py [path/to/exact_dual_b7free_m6.json]
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
from fractions import Fraction

F = Fraction


def window_sums_mod(p: int, R: tuple[int, ...], j: int) -> list[int]:
    mod = j * p
    seq = [p * t + r for t in range(j + 4) for r in R]
    return sorted({sum(seq[i:i + j]) % mod for i in range(len(R))})


def build_exact_lp_spec():
    """Canonical exact-Fraction LP specification for u_0 = 1/6, B7 FREE ({B3, B8}), m=12 + m4,m3,m6 j<=5."""
    u0 = F(1, 6)
    m = 12
    j_max = 7
    fixed_rows = [
        (F(1, 5), F(1, 4), 1, (0,)),  # B3
        (F(2, 5), F(1, 2), 2, (0,)),  # B8
    ]

    pts = {u0, F(1, 2), F(1)}
    for u, v, p, R in fixed_rows:
        pts.add(u)
        pts.add(v)
        for j in range(2, j_max + 1):
            if j * u <= 1:
                pts.add(j * u)
            if j * v <= 1:
                pts.add(j * v)
    for _ in range(2):
        add = set()
        for y in pts:
            for j in range(2, j_max + 1):
                q = y / j
                if u0 < q < F(1, 2):
                    add.add(q)
        pts |= add
    bps = sorted(x for x in pts if u0 <= x <= F(1, 2))
    low_ints = [(bps[i], bps[i + 1]) for i in range(len(bps) - 1)]

    hi_pts = {F(1, 2), F(1)}
    for u, v in low_ints:
        for j in range(2, j_max + 1):
            if F(1, 2) < j * u < F(1):
                hi_pts.add(j * u)
            if F(1, 2) < j * v < F(1):
                hi_pts.add(j * v)
    for u, v, p, R in fixed_rows:
        for j in range(1, j_max + 1):
            if F(1, 2) < j * u < F(1):
                hi_pts.add(j * u)
            if F(1, 2) < j * v < F(1):
                hi_pts.add(j * v)
    hi_bps = sorted(hi_pts)
    hi_ints = [(hi_bps[i], hi_bps[i + 1]) for i in range(len(hi_bps) - 1)]

    var_idx: dict = {}
    lb: list[Fraction] = []
    ub: list[Fraction] = []
    c: list[Fraction] = []
    is_phi: list[bool] = []
    nv = 0

    def add_var(k, lo: Fraction, hi: Fraction, cost: Fraction, phi_flag: bool = False):
        nonlocal nv
        var_idx[k] = nv
        lb.append(lo)
        ub.append(hi)
        c.append(cost)
        is_phi.append(phi_flag)
        nv += 1
        return nv - 1

    eq_rows: list[list[tuple[int, int]]] = []
    eq_rhs: list[Fraction] = []
    ub_rows: list[list[tuple[int, int]]] = []
    ub_rhs: list[Fraction] = []

    def add_eq(terms: list[tuple[int, int]], rhs: Fraction):
        eq_rows.append(terms)
        eq_rhs.append(rhs)

    def add_ub(terms: list[tuple[int, int]], rhs: Fraction) -> int:
        ridx = len(ub_rows)
        ub_rows.append(terms)
        ub_rhs.append(rhs)
        return ridx

    def get_fx(xmid: Fraction):
        for u, v, p, R in fixed_rows:
            if u < xmid <= v:
                return (u, v, p, R)
        return None

    low_j_list = []
    for i, (u, v) in enumerate(low_ints):
        js = [j for j in range(1, j_max + 1) if j * u < 1]
        low_j_list.append(js)
        wi = v - u
        for j in js:
            for r in range(m):
                add_var(("s", i, j, r), F(0), F(1, m), -wi if j == 1 else F(0))
    for h, (u, v) in enumerate(hi_ints):
        wh = v - u
        for r in range(m):
            add_var(("f", h, r), F(0), F(1, m), wh)

    def exact_tj_frac(p: int, R: tuple[int, ...], j: int) -> list[Fraction]:
        mod = j * p
        ts = window_sums_mod(p, R, j)
        vec = [F(0)] * m
        if mod % m == 0:
            for t in ts:
                vec[t % m] += F(1, mod)
        else:
            L = math.lcm(mod, m)
            for t in ts:
                for q in range(L // mod):
                    vec[(t + q * mod) % m] += F(1, L)
        return vec

    def add_order_flow(i: int, mod_k: int, order_J: int, ha: dict, js: list[int], tag: str):
        a = {jj: {r % mod_k for r in ha.get(jj, set(range(m)))} for jj in (1, 2, 3, 4)}
        K = order_J - 1
        states = [()]
        for pos in range(K):
            nxt = []
            for st in states:
                for x in sorted(a[1]):
                    ok = True
                    for ln in range(2, min(pos + 1, 4) + 1):
                        if ln in a and (sum(st[pos - ln + 1:]) + x) % mod_k not in a[ln]:
                            ok = False
                            break
                    if ok:
                        nxt.append(st + (x,))
            states = nxt
        nid = {st: idx for idx, st in enumerate(states)}
        in_e = [[] for _ in range(len(states))]
        out_e = [[] for _ in range(len(states))]
        by_jr: dict[tuple[int, int], list[int]] = {}
        len_t: list[tuple[int, int]] = []
        ecnt = 0
        for st in states:
            uid = nid[st]
            last = st[-1]
            for step in range(1, mod_k + 1):
                x = (last + step) % mod_k
                if x not in a[1]:
                    continue
                ok = True
                for ln in (2, 3, 4):
                    if ln <= order_J and ln in a and (sum(st[K - ln + 1:]) + x) % mod_k not in a[ln]:
                        ok = False
                        break
                if not ok:
                    continue
                nst = st[1:] + (x,)
                vid = add_var((tag, i, ecnt), F(0), F(1), F(0), phi_flag=True)
                ecnt += 1
                out_e[uid].append(vid)
                in_e[nid[nst]].append(vid)
                len_t.append((vid, step))
                for jj in range(1, order_J + 1):
                    if jj in js:
                        val = (sum(st[K - jj + 1:]) + x) % mod_k
                        by_jr.setdefault((jj, val), []).append(vid)
        for uid in range(len(states)):
            if in_e[uid] or out_e[uid]:
                add_eq([(vid, 1) for vid in out_e[uid]] + [(vid, -1) for vid in in_e[uid]], F(0))
        add_ub(len_t, F(1))
        for jj in range(1, order_J + 1):
            if jj not in js:
                continue
            for ck in range(mod_k):
                add_eq(
                    [(var_idx[("s", i, jj, r)], jj) for r in range(m) if r % mod_k == ck]
                    + [(vid, -1) for vid in by_jr.get((jj, ck), [])],
                    F(0),
                )

    for i, (iu, iv) in enumerate(low_ints):
        fx = get_fx((iu + iv) / 2)
        if fx is not None:
            _, _, p, R = fx
            for j in low_j_list[i]:
                vec = exact_tj_frac(p, R, j)
                for r in range(m):
                    idx = var_idx[("s", i, j, r)]
                    lb[idx] = vec[r]
                    ub[idx] = vec[r]
            continue
        ha = {}
        for j in low_j_list[i]:
            if j < 2:
                continue
            ju, jv = j * iu, j * iv
            if jv <= F(1, 2):
                forb_r = set()
                for fu, fv, fp, fR in fixed_rows:
                    if fu <= ju and jv <= fv and m % fp == 0:
                        for r in range(m):
                            if r % fp in fR:
                                forb_r.add(r)
                if forb_r:
                    ha[j] = set(range(m)) - forb_r
        for j, aset in ha.items():
            if j in low_j_list[i]:
                for r in range(m):
                    if r not in aset:
                        ub[var_idx[("s", i, j, r)]] = F(0)
        for j in low_j_list[i]:
            if j >= 2:
                add_eq(
                    [(var_idx[("s", i, j, r)], j) for r in range(m)]
                    + [(var_idx[("s", i, 1, r)], -1) for r in range(m)],
                    F(0),
                )
        js = low_j_list[i]
        K = min(max(js), 3)
        if K >= 2:
            add_order_flow(i, 12, K, ha, js, "p12")
        if 5 in js:
            add_order_flow(i, 4, 5, ha, js, "p4_5")
            add_order_flow(i, 3, 5, ha, js, "p3_5")
            add_order_flow(i, 6, 5, ha, js, "p6_5")

    for i, (iu, iv) in enumerate(low_ints):
        fx_i = get_fx((iu + iv) / 2)
        for j in low_j_list[i]:
            if j < 2:
                continue
            ju, jv = j * iu, j * iv
            if ju >= F(1, 2):
                continue
            for k, (ku, kv) in enumerate(low_ints):
                if max(ju, ku) < min(jv, kv):
                    fx_k = get_fx((ku + kv) / 2)
                    if fx_i is not None and fx_k is not None:
                        continue
                    for r in range(m):
                        add_ub([(var_idx[("s", i, j, r)], 1), (var_idx[("s", k, 1, r)], 1)], F(1, m))

    for h, (hu, hv) in enumerate(hi_ints):
        hmid = (hu + hv) / 2
        hits = []
        for i, (iu, iv) in enumerate(low_ints):
            fx = get_fx((iu + iv) / 2)
            for j in low_j_list[i]:
                if j < 2:
                    continue
                if j * iu <= hmid <= j * iv:
                    for r in range(m):
                        add_ub([(var_idx[("s", i, j, r)], 1), (var_idx[("f", h, r)], -1)], F(0))
                    if fx is not None:
                        hits.append((fx[2], fx[3], j))
        if hits:
            L = m
            for p, R, j in hits:
                L = math.lcm(L, j * p)
            cov = bytearray(L)
            for p, R, j in hits:
                mod = j * p
                for t in window_sums_mod(p, R, j):
                    for x in range(t, L, mod):
                        cov[x] = 1
            cnt = [0] * m
            for x in range(L):
                if cov[x]:
                    cnt[x % m] += 1
            for r in range(m):
                idx = var_idx[("f", h, r)]
                lb[idx] = max(lb[idx], F(cnt[r], L))

    return {
        "nv": nv,
        "lb": lb,
        "ub": ub,
        "c": c,
        "is_phi": is_phi,
        "eq_rows": eq_rows,
        "eq_rhs": eq_rhs,
        "ub_rows": ub_rows,
        "ub_rhs": ub_rhs,
    }


def verify_dual_int(spec: dict, u_eq_int: list[int], u_ub_int: list[int], DEN: int) -> dict:
    """100% pure-integer exact arithmetic weak-duality verification (zero float64!)."""
    Q_data = 1
    for arr in (spec["c"], spec["lb"], spec["ub"], spec["eq_rhs"], spec["ub_rhs"]):
        for q in arr:
            Q_data = math.lcm(Q_data, q.denominator)
    nv = spec["nv"]
    assert all(u >= 0 for u in u_ub_int), "Negative u_ub!"

    r_num = [int(q * Q_data) * DEN for q in spec["c"]]
    for ridx, terms in enumerate(spec["eq_rows"]):
        u = u_eq_int[ridx]
        if u == 0:
            continue
        uq = u * Q_data
        for k, a_val in terms:
            r_num[k] -= a_val * uq
    for ridx, terms in enumerate(spec["ub_rows"]):
        u = u_ub_int[ridx]
        if u == 0:
            continue
        uq = u * Q_data
        for k, a_val in terms:
            r_num[k] += a_val * uq

    S_eq = 0
    for ridx, u in enumerate(u_eq_int):
        if u != 0:
            S_eq += u * int(spec["eq_rhs"][ridx] * Q_data)
    S_ub = 0
    for ridx, u in enumerate(u_ub_int):
        if u != 0:
            S_ub += u * int(spec["ub_rhs"][ridx] * Q_data)
    S_bd = 0
    min_r_phi = None
    neg_phi_cnt = 0
    neg_sf_cnt = 0
    for k in range(nv):
        rk = r_num[k]
        if spec["is_phi"][k]:
            if min_r_phi is None or rk < min_r_phi:
                min_r_phi = rk
            if rk < 0:
                neg_phi_cnt += 1
        elif rk < 0:
            neg_sf_cnt += 1
        if rk >= 0:
            S_bd += rk * int(spec["lb"][k] * Q_data)
        else:
            S_bd += rk * int(spec["ub"][k] * Q_data)

    D_num = (S_eq - S_ub) * Q_data + S_bd
    D_den = DEN * Q_data * Q_data
    D_star = Fraction(D_num, D_den)
    delta_ub = Fraction(1, 2) - D_star
    return {
        "delta_ub": delta_ub,
        "D_star": D_star,
        "Q_data": Q_data,
        "min_r_phi": Fraction(min_r_phi, DEN * Q_data) if min_r_phi is not None else Fraction(0),
        "neg_phi_cnt": neg_phi_cnt,
        "neg_sf_cnt": neg_sf_cnt,
        "nnz_u_eq": sum(1 for u in u_eq_int if u != 0),
        "nnz_u_ub": sum(1 for u in u_ub_int if u != 0),
    }


def main():
    if len(sys.argv) > 1:
        cert_path = pathlib.Path(sys.argv[1])
    else:
        cert_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_dual_b7free_m6.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    spec = build_exact_lp_spec()
    assert spec["nv"] == cert["nv"]
    assert len(spec["eq_rows"]) == cert["n_eq"]
    assert len(spec["ub_rows"]) == cert["n_ub"]

    u_eq_int = [0] * cert["n_eq"]
    for idx, val in cert["u_eq_sparse"]:
        u_eq_int[idx] = int(val)
    u_ub_int = [0] * cert["n_ub"]
    for idx, val in cert["u_ub_sparse"]:
        assert int(val) >= 0, f"Negative u_ub at {idx}: {val}"
        u_ub_int[idx] = int(val)

    ver = verify_dual_int(spec, u_eq_int, u_ub_int, int(cert["den"]))
    assert ver["neg_phi_cnt"] == 0, f"neg_phi_cnt={ver['neg_phi_cnt']}"
    assert str(ver["delta_ub"]) == cert["exact_delta_ub_str"], "Exact Fraction mismatch!"
    assert ver["delta_ub"] < Fraction(557, 1000)
    assert ver["delta_ub"] < Fraction(14, 25)
    print("INDEPENDENT PURE-FRACTION DUAL VERIFICATION: PASS!")
    print(f"  File:        {cert_path.name} ({cert_path.stat().st_size:,} bytes)")
    print(f"  Dims:        nv={cert['nv']}, n_eq={cert['n_eq']}, n_ub={cert['n_ub']}")
    print(f"  Dual nnz:    u_eq={ver['nnz_u_eq']}, u_ub={ver['nnz_u_ub']}")
    print(f"  DEN:         {cert['den']:,}, Q_data: {ver['Q_data']:,}")
    print(f"  min_r_phi:   {float(ver['min_r_phi']):+.3e} (neg_phi_cnt={ver['neg_phi_cnt']})")
    print(f"  neg_sf_cnt:  {ver['neg_sf_cnt']} (exact finite ub=1/12)")
    print(f"  Primal LP:   {cert['primal_highs_float64']:.12f}")
    print(f"  EXACT UB:    {float(ver['delta_ub']):.12f}  (< 557/1000 = 0.557 AND < 14/25 = 0.560!)")
    print(f"  Gap:         {float(ver['delta_ub']) - cert['primal_highs_float64']:+.3e}")
    print(f"  num/den len: {len(str(ver['delta_ub'].numerator))}/{len(str(ver['delta_ub'].denominator))} digits")


if __name__ == "__main__":
    main()
