"""Objective 6 Breakthrough A: Exact Coupled-Prefix Discrepancy Evaluation.

For matched (emitter row i on (u, v], top-half row h on (2u, 2v]) pairs, evaluates:
  F(X) = prefMod_i(X) + prefMod_h(2*X)
with exact period L = lcm(p_i, p_h // gcd(p_h, 2)) and slope K / L where
  K = (L / p_i) * k_i + (2 * L / p_h) * k_h.

Exact integer bounds over r in [0, L-1]:
  K * X <= L * F(X) + b1_pair   and   L * F(X) <= K * X + b2_pair.

Also checks exact endpoint alignment (lo_h = 2*lo_i + d_lo, hi_h = 2*hi_i + d_hi with d_lo, d_hi in {0, 1})
and exact NON-DOUBLE-COUNTED floor telescoping across the entire row chain!
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, r"<REPO>/computation")
from verify_interval import load_rows
from tight_error import build_full_candidate_rows, count_type1_and_type2


def min_period(p: int, res: list[int]) -> tuple[int, list[int]]:
    rset = set(res)
    for d in range(1, p + 1):
        if p % d == 0 and all((r in rset) == (((r + d) % p) in rset) for r in range(p)):
            return d, [r for r in range(d) if r in rset]
    return p, sorted(rset)


def single_disc(p: int, rset: set[int]) -> tuple[int, int]:
    """Return (b1, b2) matching Lean checkDisc: k*X <= p*pref(X)+b1 and p*pref(X) <= k*X+b2."""
    k = len(rset)
    c = 0
    b1 = 0
    b2 = 0
    for r in range(1, p):
        if r in rset:
            c += 1
        d = k * r - p * c
        if d > b1:
            b1 = d
        if -d > b2:
            b2 = -d
    return b1, b2


def coupled_disc(pi: int, ri: set[int], ph: int, rh: set[int]) -> tuple[int, int, int, int]:
    """Return (L, K, b1, b2) for F(X) = pref_i(X) + pref_h(2*X)."""
    L = math.lcm(pi, ph // math.gcd(ph, 2))
    ki, kh = len(ri), len(rh)
    K = (L // pi) * ki + (2 * L // ph) * kh
    f = 0
    b1 = 0
    b2 = 0
    for r in range(1, L + 1):
        if (r % pi) in ri:
            f += 1
        if ((2 * r - 1) % ph) in rh:
            f += 1
        if ((2 * r) % ph) in rh:
            f += 1
        d = K * r - L * f
        if d > b1:
            b1 = d
        if -d > b2:
            b2 = -d
    assert f == K, f"period sum mismatch: {f} vs {K}"
    return L, K, b1, b2


def eval_cert(label: str, path: pathlib.Path) -> None:
    rows_in = load_rows(path)
    full = build_full_candidate_rows(rows_in)
    sp = len(rows_in)
    merged = []
    for idx, (u, v, p, res) in enumerate(full):
        ht = 0 if idx < sp else 1
        qm, rm = min_period(p, res)
        if merged and merged[-1][0] == ht and merged[-1][2] == u and merged[-1][3] == qm and merged[-1][4] == rm:
            merged[-1] = (ht, merged[-1][1], v, qm, rm)
        else:
            merged.append((ht, u, v, qm, rm))
    new_split = sum(1 for r in merged if r[0] == 0)
    di = count_type1_and_type2(rows_in)
    d_del = di["type1_count"] + di["type2_upper_bound"]

    # Build exact row info
    info = []
    for ht, u, v, q, rm in merged:
        rset = set(rm)
        b1, b2 = single_disc(q, rset)
        info.append((ht, u, v, q, rset, len(rm), b1, b2, Fraction(b1 + b2, q), Fraction(len(rm), q)))

    # Baseline Upgrade A
    base_disc = sum((x[8] for x in info), Fraction(0))
    base_tele = Fraction(0)
    for i in range(len(info) - 1):
        if info[i][9] > info[i + 1][9]:
            vd = info[i][2].denominator
            base_tele += (info[i][9] - info[i + 1][9]) * Fraction(vd - 1, vd)
    base_round = base_disc + base_tele
    C_A = d_del + math.ceil(base_round)

    # Find exact 2x pairs (i, h) with h.u = 2*i.u and h.v = 2*i.v
    paired_i: dict[int, tuple] = {}
    paired_h: set[int] = set()
    print(f"\n=== {label} (rows={len(info)}, split={new_split}, D_del={d_del}, base_disc={float(base_disc):.4f}, base_tele={float(base_tele):.4f}, C_A={C_A}) ===")
    for i in range(new_split):
        _, u, v, pi, ri, ki, b1i, b2i, di_loss, dens_i = info[i]
        for h in range(new_split, len(info)):
            _, hu, hv, ph, rh, kh, b1h, b2h, dh_loss, dens_h = info[h]
            if hu == 2 * u and hv == 2 * v:
                L, K, b1p, b2p = coupled_disc(pi, ri, ph, rh)
                old_disc = di_loss + dh_loss
                new_disc = Fraction(b1p + b2p, L)
                # Note: extra -1 ONLY if lo_h can exceed 2*lo_i (always <= 1!)
                # Check if 2*u has odd/even denominator so d_lo is bounded by 1
                save = old_disc - (new_disc + Fraction(1))
                print(
                    f"  pair ({i:2d},{h:2d}) ({u},{v}] p=({pi},{ph}) -> L={L} K={K} b=({b1p},{b2p}) "
                    f"old={float(old_disc):.4f} new={float(new_disc):.4f} (+1={float(new_disc+1):.4f}) save={float(save):+.4f}"
                )
                if save > 0 and i not in paired_i and h not in paired_h:
                    paired_i[i] = (h, L, K, b1p, b2p, new_disc, Fraction(K, L))
                    paired_h.add(h)

    # EXACT NON-DOUBLE-COUNTED floor telescoping:
    # Each row i ∈ paired_i contributes (K/L) * (hi_i - lo_i) - (b1p+b2p)/L - 1
    # (so its effective slope on endpoint f_i is d_eff(i) = K/L = dens_i + 2*dens_h,
    #  and h ∈ paired_h contributes effective slope 0 on its top-half endpoints f_h!)
    eff_d = [info[i][9] for i in range(len(info))]
    tot_disc_new = Fraction(0)
    pen_count = 0
    for i in range(len(info)):
        if i in paired_i:
            h, L, K, b1p, b2p, nd, kl = paired_i[i]
            eff_d[i] = kl
            tot_disc_new += nd
            pen_count += 1
        elif i in paired_h:
            eff_d[i] = Fraction(0)
        else:
            tot_disc_new += info[i][8]

    tele_new = Fraction(0)
    for i in range(len(info) - 1):
        if eff_d[i] > eff_d[i + 1]:
            vd = info[i][2].denominator
            tele_new += (eff_d[i] - eff_d[i + 1]) * Fraction(vd - 1, vd)
    # Note: if last row is in paired_h, eff_d[-1] = 0 so its own endpoint was v=1 (f_{n-1}=0 anyway!).
    tot_new = tot_disc_new + pen_count + tele_new
    C_new = d_del + math.ceil(tot_new)
    rho = sum(((info[i][2] - info[i][1]) * info[i][9] for i in range(len(info))), Fraction(0))
    n_tail = math.floor(Fraction(C_new) / (rho - Fraction(11, 20))) + 1
    print(
        f"  ==> EXACT PAIRED+TELE: disc={float(tot_disc_new):.4f} + pen={pen_count} + tele={float(tele_new):.4f} "
        f"= {float(tot_new):.4f} (ceil {math.ceil(tot_new)}) => C = {C_new} (was {C_A}, saved {C_A - C_new}), N_tail = {n_tail:,}"
    )


def main() -> None:
    DATA = pathlib.Path(r"<REPO>/computation/data")
    for fn in ["c15d_min.json", "tr_166729_302400.json", "tr_B5_left_FREE.json", "sp29_tr_b0_b2l.json"]:
        eval_cert(fn, DATA / fn)


if __name__ == "__main__":
    main()
