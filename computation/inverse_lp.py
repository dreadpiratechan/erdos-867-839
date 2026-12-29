"""Campaign III Inverse Optimization & Higher-Order LP Bounds (HiGHS).

Computes:
1. Fine-grid continuous relaxation upper bounds (M = 480, 720, 1440) with j = 2..15
   monotonicity constraints:
     - e(y) + e(y/j)/j <= 1          for y <= 1/2   (emitter C1 necessary condition)
     - f(y) >= e(y/j)/j              for y > 1/2    (top-half shadow necessary condition)
     - Optional pairwise sum-disjointness lower bounds when two j-families collide
       on incompatible residue densities.
2. INVERSE OPTIMIZATION: constrains delta >= target (0.5506, 0.551, 0.555) and
   minimizes L1 deviation from c15d / cakirmert profiles, revealing EXACTLY where
   mass MUST be placed to surpass Lores (1380992183/2508226560)!
3. Higher-order restricted-family bounds: 0-mod-3 lower shield, 2^k lower shield,
   and disconnected emitter window sensitivity.
"""
from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from exact_eval import load_rows, evaluate_rows, C15D_RHO, LORES_RHO


def profile_on_bins(rows, M: int) -> np.ndarray:
    e = np.zeros(M // 2, dtype=float)
    for b in range(M // 2):
        lo = Fraction(b, M)
        hi = Fraction(b + 1, M)
        mass = Fraction(0)
        for u, v, p, res in rows:
            a = max(lo, u)
            c = min(hi, v)
            if c > a:
                mass += (c - a) * Fraction(len(res), p)
        e[b] = float(mass * M)
    return e


def build_lp(M: int = 720, u0: float = 1 / 8, j_max: int = 12,
             fix_bins: dict[int, tuple[float, float]] | None = None,
             extra_emit_cap: list[tuple[float, float, float]] | None = None):
    """Variables: e[0..H-1] in [0,1] on (b/M, (b+1)/M], f[0..H-1] in [0,1] on ((H+b)/M, (H+b+1)/M]."""
    assert M % 2 == 0
    H = M // 2
    n_vars = 2 * H  # e[0..H-1], f[0..H-1]

    # Bounds
    lb = np.zeros(n_vars)
    ub = np.ones(n_vars)
    for b in range(H):
        if (b + 1) / M <= u0 + 1e-12:
            ub[b] = 0.0
    if fix_bins:
        for b, (lo, hi) in fix_bins.items():
            lb[b] = max(lb[b], lo)
            ub[b] = min(ub[b], hi)
    if extra_emit_cap:
        for a, c, cap in extra_emit_cap:
            for b in range(H):
                if (b + 0.5) / M > a and (b + 0.5) / M < c:
                    ub[b] = min(ub[b], cap)

    rows_i = []
    cols_j = []
    vals = []
    b_ub = []
    row_idx = 0

    def add_row(terms: list[tuple[int, float]], rhs: float):
        nonlocal row_idx
        for c, v in terms:
            rows_i.append(row_idx)
            cols_j.append(c)
            vals.append(v)
        b_ub.append(rhs)
        row_idx += 1

    # Pointwise monotonicity: for each bin y and j in [2, j_max],
    # average density of e on (y_lo/j, y_hi/j] contributes >= (1/j)*avg_e to bin y.
    for b in range(M):
        y_lo = b / M
        y_hi = (b + 1) / M
        for j in range(2, j_max + 1):
            x_lo = y_lo / j
            x_hi = y_hi / j
            if x_hi <= u0 + 1e-12:
                continue
            b_start = max(0, int(np.floor(x_lo * M)))
            b_end = min(H, int(np.ceil(x_hi * M)))
            # Exact overlap weights summing to 1 over (x_lo, x_hi]
            w_sum = x_hi - x_lo
            terms = []
            for xb in range(b_start, b_end):
                ov = min(x_hi, (xb + 1) / M) - max(x_lo, xb / M)
                if ov > 1e-15:
                    terms.append((xb, (ov / w_sum) / j))
            if not terms:
                continue
            if b < H:
                # e[b] + (1/j)*avg_e <= 1
                add_row([(b, 1.0)] + terms, 1.0)
            else:
                # (1/j)*avg_e - f[b - H] <= 0
                add_row(terms + [(H + (b - H), -1.0)], 0.0)

    from scipy.sparse import csr_matrix
    A_ub = csr_matrix((vals, (rows_i, cols_j)), shape=(row_idx, n_vars))
    b_ub = np.array(b_ub)
    # Maximize 0.5 + (1/M) * (sum e - sum f) <=> minimize (sum f - sum e) / M
    c_obj = np.zeros(n_vars)
    c_obj[:H] = -1.0 / M
    c_obj[H:] = +1.0 / M
    return c_obj, A_ub, b_ub, lb, ub


def solve_ub(M: int = 720, u0: float = 1 / 8, j_max: int = 12, **kw) -> dict:
    c_obj, A_ub, b_ub, lb, ub = build_lp(M, u0, j_max, **kw)
    bounds = list(zip(lb, ub))
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, res.message
    H = M // 2
    e = res.x[:H]
    f = res.x[H:]
    val = 0.5 - res.fun
    emit = float(e.sum() / M)
    top_surv = float(0.5 - f.sum() / M)
    return {"u0": u0, "M": M, "ub": val, "emit": emit, "top_surv": top_surv, "e": e, "f": f}


def inverse_min_deviation(M: int, u0: float, ref_e: np.ndarray, target_delta: float, j_max: int = 12) -> dict:
    """Minimize ||e - ref_e||_1 / M subject to delta >= target_delta."""
    c_base, A_ub, b_ub, lb, ub = build_lp(M, u0, j_max)
    H = M // 2
    n_base = 2 * H
    # Add d[0..H-1] >= |e - ref_e|
    from scipy.sparse import csr_matrix, vstack, hstack, eye
    n_total = n_base + H
    # Constraint 1: delta >= target <=> (sum f - sum e)/M <= 0.5 - target
    delta_row = csr_matrix((c_base.reshape(1, -1)))
    zeros_1H = csr_matrix((1, H))
    top_A = hstack([delta_row, zeros_1H])
    base_A = hstack([A_ub, csr_matrix((A_ub.shape[0], H))])
    # e - d <= ref_e  and  -e - d <= -ref_e
    I_H = eye(H, format="csr")
    Z_HH = csr_matrix((H, H))
    dev_pos = hstack([I_H, Z_HH, -I_H])
    dev_neg = hstack([-I_H, Z_HH, -I_H])
    A_all = vstack([base_A, top_A, dev_pos, dev_neg])
    b_all = np.concatenate([b_ub, [0.5 - target_delta], ref_e, -ref_e])
    c_obj = np.concatenate([np.zeros(n_base), np.ones(H) / M])
    bounds = list(zip(lb, ub)) + [(0.0, 1.0)] * H
    res = linprog(c_obj, A_ub=A_all, b_ub=b_all, bounds=bounds, method="highs")
    if not res.success:
        return {"feasible": False, "msg": res.message}
    e = res.x[:H]
    diff = e - ref_e
    # Summarize top 10 interval deltas (coarse width 1/24)
    chunks = []
    step = M // 48  # bins of width 1/48
    for k in range(0, H, step):
        d = float(diff[k:k + step].mean())
        if abs(d) > 0.01:
            chunks.append((f"({k}/{M}, {k+step}/{M}]", round(float(ref_e[k:k+step].mean()), 3), round(float(e[k:k+step].mean()), 3), round(d, 3)))
    chunks.sort(key=lambda t: -abs(t[3]))
    return {
        "feasible": True,
        "target": target_delta,
        "l1_dev": float(res.fun),
        "emit": float(e.sum() / M),
        "top_surv": float(0.5 - res.x[H:2*H].sum() / M),
        "largest_shifts": chunks[:10],
    }


def main():
    out = {"cutoff_sweep_M720": [], "restricted": {}, "inverse_from_c15d": [], "inverse_from_cak": []}
    print("=== 1. Fine-Grid LP Upper Bound Sweep (M = 720, j = 2..15) ===")
    for label, u0 in [("1/5", 1/5), ("1/6", 1/6), ("1/7", 1/7), ("1/8", 1/8), ("1/9", 1/9), ("1/10", 1/10), ("1/12", 1/12), ("1/16", 1/16)]:
        r = solve_ub(M=720, u0=u0, j_max=15)
        out["cutoff_sweep_M720"].append({"label": label, "u0": u0, "ub": r["ub"], "emit": r["emit"], "top_surv": r["top_surv"]})
        print(f"  u0={label:4s}  UB={r['ub']:.6f}  emit={r['emit']:.6f}  top_surv={r['top_surv']:.6f}")

    # Load c15d and cakirmert profiles
    data_dir = pathlib.Path(__file__).resolve().parent / "data"
    c15d_rows = load_rows(data_dir / "c15d_min.json")
    e_c15d = profile_on_bins(c15d_rows, 720)
    cak_rows = load_rows(data_dir / "cak243_529841_967680.json")
    e_cak = profile_on_bins(cak_rows, 720)

    print("\n=== 2. Restricted-Family Upper Bounds (M = 720) ===")
    # A. 0-mod-3 lower shield on (1/8, 1/5]: e <= 1/3
    r_m3 = solve_ub(M=720, u0=1/8, j_max=15, extra_emit_cap=[(1/8, 1/5, 1/3)])
    out["restricted"]["lower_le_1_3"] = {k: r_m3[k] for k in ("ub", "emit", "top_surv")}
    print(f"  (1/8, 1/5] <= 1/3 (0-mod-3 cap):          UB={r_m3['ub']:.6f}")
    # B. Even-top spine + (1/5,1/4]=1 + (1/3,2/5]<=2/3
    fix_c15d_spine = {}
    for b in range(360):
        x = (b + 0.5) / 720
        if 1/5 < x < 1/4: fix_c15d_spine[b] = (1.0, 1.0)
        elif 1/3 < x < 2/5: fix_c15d_spine[b] = (0.0, 2/3)
        elif 2/5 < x < 1/2: fix_c15d_spine[b] = (0.0, 0.5)
    r_sp = solve_ub(M=720, u0=1/8, j_max=15, fix_bins=fix_c15d_spine)
    out["restricted"]["c15d_spine_u18"] = {k: r_sp[k] for k in ("ub", "emit", "top_surv")}
    print(f"  c15d spine locked, u0=1/8:                UB={r_sp['ub']:.6f}")
    r_sp16 = solve_ub(M=720, u0=1/16, j_max=16, fix_bins=fix_c15d_spine)
    out["restricted"]["c15d_spine_u116"] = {k: r_sp16[k] for k in ("ub", "emit", "top_surv")}
    print(f"  c15d spine locked, u0=1/16:               UB={r_sp16['ub']:.6f}")

    # C. Inverse optimization from c15d and cak243 to hit 0.5506, 0.552, 0.555
    print("\n=== 3. Inverse Optimization: Minimum L1 Shift from c15d ===")
    for tgt in [0.5506, 0.552, 0.555, 0.560]:
        inv = inverse_min_deviation(720, 1/8, e_c15d, tgt, j_max=15)
        out["inverse_from_c15d"].append(inv)
        print(f"  target={tgt:.4f}  feasible={inv['feasible']}  L1={inv.get('l1_dev', -1):.6f}  top shifts={inv.get('largest_shifts', [])[:4]}")

    print("\n=== 4. Inverse Optimization: Minimum L1 Shift from cak243 (u0=1/8) ===")
    for tgt in [0.5506, 0.552, 0.555]:
        inv = inverse_min_deviation(720, 1/8, e_cak, tgt, j_max=15)
        out["inverse_from_cak"].append(inv)
        print(f"  target={tgt:.4f}  feasible={inv['feasible']}  L1={inv.get('l1_dev', -1):.6f}  top shifts={inv.get('largest_shifts', [])[:4]}")

    out_path = pathlib.Path(__file__).resolve().parent / "inverse_lp.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
