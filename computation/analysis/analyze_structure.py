"""Structural analysis and publication figure generator for c15d (166379/302400).

1. Computes minimal true period Q_b of each band of construction_G120_Q144_c15d.json.
2. Computes exact per-cell emitter density and per-cell top density (1 - |F_k|/P),
   plus the overlap savings in the top half [60, 120) (where multiple j-term sums coincide).
3. Computes the exact (C1) emitter-to-receiver interaction summary.
4. Generates publication-quality figures in manuscript/figures/:
     - band_profile.pdf / band_profile.png
     - density_progression.pdf / density_progression.png
5. Saves human-readable JSON summary to computation/analysis/structure_c15d.json.
"""
from __future__ import annotations

import json
import math
import pathlib
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
DATA = ROOT / "computation" / "data"
FIG_DIR = ROOT / "manuscript" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def minimal_period(residues: list[int], Q: int) -> int:
    s = set(residues)
    for d in range(1, Q + 1):
        if Q % d != 0:
            continue
        if all(((r + d) % Q) in s for r in s):
            return d
    return Q


def window_sums_mod(els: list[int], Q: int, j: int, mod: int) -> set[int]:
    if not els:
        return set()
    p = len(els)
    out = set()
    for s in range(p):
        tot = 0
        for t in range(j):
            idx = s + t
            tot += els[idx % p] + Q * (idx // p)
        out.add(tot % mod)
    return out


def analyze_c15d() -> dict:
    tbl = json.loads((DATA / "construction_G120_Q144_c15d.json").read_text(encoding="utf-8"))
    G, Q, c0 = tbl["G"], tbl["Q"], tbl["c0"]
    H = G // 2
    J = (G - 1) // c0
    P = Q
    for j in range(2, J + 1):
        P = math.lcm(P, j * Q)

    E = {}
    band_info = []
    for lo, hi, res in tbl["bands"]:
        res_sorted = sorted(set(res))
        qmin = minimal_period(res_sorted, Q)
        sub = sorted(r for r in res_sorted if r < qmin)
        # Check mod-3 / mod-2 / mod-4 structure
        mod2 = {r % 2 for r in res_sorted}
        mod3 = {r % 3 for r in res_sorted}
        mod4 = {r % 4 for r in res_sorted}
        dens = Fraction(len(res_sorted), Q)
        band_info.append({
            "lo": lo, "hi": hi, "width": hi - lo + 1,
            "interval": f"[{lo}/{G}, {hi+1}/{G})",
            "count_mod_144": len(res_sorted),
            "density": str(dens),
            "density_float": float(dens),
            "minimal_period": qmin,
            "count_mod_min_period": len(sub),
            "sub_residues": sub,
            "residues_mod_2": sorted(mod2),
            "residues_mod_3": sorted(mod3),
            "residues_mod_4": sorted(mod4),
        })
        for c in range(lo, hi + 1):
            E[c] = res_sorted

    # Per-cell densities over all G = 120 cells [0, 120)
    cell_density = np.zeros(G)
    top_multiplicity = np.zeros(G)
    top_raw_sum = 0
    top_union_sum = 0
    top_cell_stats = []
    for c in range(c0, H):
        cell_density[c] = len(E[c]) / Q

    for k in range(H, G):
        hitters = []
        raw = 0
        mask = 0
        for j in range(2, J + 1):
            c = k // j
            if c0 <= c < H and E.get(c):
                T = window_sums_mod(E[c], Q, j, j * Q)
                raw += len(T) * (P // (j * Q))
                hitters.append((c, j, len(T), j * Q))
                sub = 0
                for r in T:
                    sub |= 1 << r
                reps = P // (j * Q)
                cur = sub
                w = j * Q
                full = 0
                while reps > 0:
                    if reps & 1:
                        full = (full << w) | cur
                    cur = (cur << w) | cur
                    w <<= 1
                    reps >>= 1
                mask |= full
        cnt = mask.bit_count()
        top_raw_sum += raw
        top_union_sum += cnt
        cell_density[k] = 1.0 - cnt / P
        top_multiplicity[k] = raw / cnt if cnt > 0 else 0.0
        top_cell_stats.append({
            "k": k, "surviving": str(Fraction(P - cnt, P)),
            "forbidden_frac": float(cnt / P),
            "raw_frac": float(raw / P),
            "overlap_saved": float((raw - cnt) / P),
            "hitters": hitters,
        })

    # Compute exact (C1) interaction matrix (band -> band)
    c1_edges = []
    for b_idx, b in enumerate(band_info):
        c_rep = b["lo"]
        res = E[c_rep]
        for j in range(2, J + 1):
            S = window_sums_mod(res, Q, j, Q)
            hit_bands = set()
            for c in range(b["lo"], b["hi"] + 1):
                for k in range(j * c, min(j * (c + 1), H)):
                    if k >= c0:
                        for t_idx, tb in enumerate(band_info):
                            if tb["lo"] <= k <= tb["hi"]:
                                hit_bands.add(t_idx)
            for t_idx in sorted(hit_bands):
                c1_edges.append({
                    "from_band": f"[{b['lo']},{b['hi']}]",
                    "j": j,
                    "to_band": f"[{band_info[t_idx]['lo']},{band_info[t_idx]['hi']}]",
                    "emitted_mod_Q": len(S),
                    "target_mod_Q": band_info[t_idx]["count_mod_144"],
                })

    summary = {
        "G": G, "H": H, "Q": Q, "c0": c0, "J": J, "P": P,
        "bands": band_info,
        "emitter_mass": str(Fraction(sum(len(E[c]) for c in range(c0, H)), Q)),
        "top_mass": str(Fraction(H * P - top_union_sum, P)),
        "top_raw_forbidden_mass": str(Fraction(top_raw_sum, P)),
        "top_union_forbidden_mass": str(Fraction(top_union_sum, P)),
        "top_overlap_gain_over_total": str(Fraction(top_raw_sum - top_union_sum, G * P)),
        "top_overlap_gain_float": float(Fraction(top_raw_sum - top_union_sum, G * P)),
        "delta": str(Fraction(sum(len(E[c]) for c in range(c0, H)) * (P // Q) + H * P - top_union_sum, G * P)),
        "c1_band_edges": c1_edges,
        "mean_emitter_density": float(sum(len(E[c]) for c in range(c0, H)) / ((H - c0) * Q)),
        "mean_top_density": float((H * P - top_union_sum) / (H * P)),
    }

    (ROOT / "computation" / "analysis" / "structure_c15d.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )
    return summary, cell_density, top_cell_stats


def make_figures(summary: dict, cell_density: np.ndarray, top_cell_stats: list[dict]) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "legend.fontsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    # Figure 1: Per-cell density profile across [0, 1] + top overlap savings panel
    G = summary["G"]
    H = summary["H"]
    x = np.arange(G) / G
    w = 1.0 / G

    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(7.6, 5.1), sharex=True,
                                   gridspec_kw={"height_ratios": [2.2, 1.0]})

    colors = ["#2b5b84" if c < H else "#2e7d5b" for c in range(G)]
    ax1.bar(x, cell_density, width=w, align="edge", color=colors, edgecolor="white", linewidth=0.25)
    ax1.axhline(166379 / 302400, color="#b22222", linestyle="--", linewidth=1.2,
                label=r"Overall density $166379/302400 \approx 0.5502$")
    ax1.axhline(13 / 24, color="#666666", linestyle=":", linewidth=1.1,
                label="Coppersmith\u2013Phillips $13/24 \\approx 0.5417$")
    ax1.axvline(0.5, color="#333333", linestyle="-", linewidth=0.9, alpha=0.7)
    ax1.text(0.3125, 1.03, "Emitter cells $[1/8, 1/2)$", ha="center", va="bottom",
             fontsize=9, color="#2b5b84", fontweight="bold")
    ax1.text(0.75, 1.03, "Top cells $[1/2, 1)$", ha="center", va="bottom",
             fontsize=9, color="#2e7d5b", fontweight="bold")
    ax1.set_ylim(0, 1.14)
    ax1.set_xlim(0, 1)
    ax1.set_ylabel("Cell density")
    ax1.set_title(r"Per-cell density profile of the $G=120, Q=144$ construction ($\rho = 166379/302400$)", pad=22)
    ax1.legend(loc="lower center", bbox_to_anchor=(0.5, 1.00), ncol=2, frameon=False, fontsize=8.5)

    # Bottom panel: forbidden-sum overlap savings in top half [1/2, 1)
    tx = np.array([s["k"] / G for s in top_cell_stats])
    saved = np.array([s["overlap_saved"] for s in top_cell_stats])
    ax2.bar(tx, saved, width=w, align="edge", color="#d97706", edgecolor="white", linewidth=0.25,
            label="Inclusion-exclusion overlap gain (saved fraction of cell)")
    ax2.axvline(0.5, color="#333333", linestyle="-", linewidth=0.9, alpha=0.7)
    ax2.set_ylabel("Saved frac.")
    ax2.set_xlabel("Normalized position $x / N$")
    ax2.set_ylim(0, max(saved.max() * 1.2, 0.1))
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.9)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "band_profile.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "band_profile.png", dpi=200, bbox_inches="tight")
    plt.close(fig)

    # Figure 2: Historical progression of finite lower bounds for #867
    entries = [
        ("Trivial\n$(N/2,N]$", 0.500000, "public_lean"),
        ("Freud\n(1993)", 19 / 36, "public_lean"),
        ("Coppersmith–\nPhillips (1996)", 13 / 24, "public_lean"),
        ("cakirmert\n(elem., Dec 2026)", 1757 / 3240, "public_lean"),
        ("Alcántara\n(Dec 20, 2026)", 9407 / 17280, "non_lean"),
        ("cakirmert\n(28-row, Dec 2026)", 151247 / 276480, "public_lean"),
        ("Ameztoy\n(Dec 21, 2026)", 1061819 / 1935360, "public_lean"),
        ("QL c15d\n(this paper)", 166379 / 302400, "ours"),
        ("Lores*\n(Dec 22, 2026)", 1380992183 / 2508226560, "private"),
    ]
    labels = [e[0] for e in entries]
    vals = [e[1] for e in entries]
    kinds = [e[2] for e in entries]
    palette = {
        "public_lean": "#3b6ea5",
        "non_lean": "#9ca3af",
        "ours": "#b22222",
        "private": "#d97706",
    }
    bar_colors = [palette[k] for k in kinds]

    fig, ax = plt.subplots(figsize=(8.0, 4.3))
    ypos = np.arange(len(entries))
    bars = ax.barh(ypos, vals, color=bar_colors, height=0.66, edgecolor="white", linewidth=0.5)
    ax.axvline(0.55, color="#333333", linestyle="--", linewidth=0.9, alpha=0.6, zorder=1, label=r"$11/20 = 0.55$")
    ax.set_yticks(ypos)
    ax.set_yticklabels(labels, fontsize=8.3)
    ax.set_xlim(0.495, 0.562)
    ax.set_xlabel(r"Lower bound on $\liminf_{N \to \infty}\, f(N)/N$", labelpad=8)
    ax.set_title("Finite consecutive-sum-free lower bounds (Erdős #867), status Dec 28, 2026")
    for b, v, k in zip(bars, vals, kinds):
        ax.text(v + 0.0005, b.get_y() + b.get_height() / 2, f"{v:.6f}",
                va="center", ha="left", fontsize=7.8, zorder=4,
                bbox=dict(facecolor="white", edgecolor="none", pad=0.8, alpha=0.92),
                fontweight="bold" if k == "ours" else "normal")
    # Custom legend below plot (no overlap with bar labels)
    from matplotlib.patches import Patch
    handles = [
        Patch(color="#b22222", label="This paper (public, Lean 4.27.0, #867 & #839)"),
        Patch(color="#3b6ea5", label="Public, Lean-verified (#867)"),
        Patch(color="#9ca3af", label="Script-checked, not Lean"),
        Patch(color="#d97706", label="*Private files; headline Lean incomplete"),
    ]
    ax.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.45, -0.20),
              ncol=2, frameon=True, facecolor="white", framealpha=0.95, fontsize=7.8)
    fig.tight_layout()
    fig.savefig(FIG_DIR / "density_progression.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "density_progression.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    summary, cell_density, top_cell_stats = analyze_c15d()
    make_figures(summary, cell_density, top_cell_stats)
    print(f"delta = {summary['delta']} ({float(Fraction(summary['delta'])):.12f})")
    print(f"emitter_mass = {summary['emitter_mass']}, top_mass = {summary['top_mass']}")
    print(f"top_overlap_gain = {summary['top_overlap_gain_over_total']} ({summary['top_overlap_gain_float']:.6f})")
    print(f"mean emitter dens = {summary['mean_emitter_density']:.6f}, mean top dens = {summary['mean_top_density']:.6f}")
    print("\nBAND PERIOD STRUCTURE:")
    for b in summary["bands"]:
        print(f"  {b['interval']:>15s}  cells [{b['lo']:2d},{b['hi']:2d}]  |E|={b['count_mod_144']:3d}/144 ({b['density_float']:.4f})  "
              f"Q_min={b['minimal_period']:3d} ({b['count_mod_min_period']:2d}/{b['minimal_period']:3d})  "
              f"mod2={b['residues_mod_2']} mod3={b['residues_mod_3']}")
    print("\nGenerated figures in", FIG_DIR)
