"""Generate coupled-prefix tight-C Lean 4 proof modules in lean-v5/Erdos/Proofs/.

Generates:
  - TrV3V5Paired.lean  (tr_166729_302400: C = 144 < 150, N_tail = 106,469)
  - TrV4V5Paired.lean  (tr_B5_left_FREE: C = 153, N_tail = 110,599)
  - C15dV5Paired.lean  (c15d_min: C = 103, N_tail = 527,919)
  - Sp29V5Paired.lean  (sp29_tr_b0_b2l: C = 158, N_tail = 270,095)

ZERO sorry, ZERO native_decide, ZERO set_option.
"""
from __future__ import annotations

import math
import pathlib
import sys
from fractions import Fraction

sys.path.insert(0, r"<REPO>/computation/v5_tools/lean_generators")
sys.path.insert(0, r"<REPO>/computation")
from verify_interval import load_rows
from tight_error import build_full_candidate_rows, count_type1_and_type2
from coupled_prefix_eval import min_period, single_disc, coupled_disc

DATA = pathlib.Path(r"<REPO>/computation/data")
OUT = pathlib.Path(r"<REPO>/lean/Erdos/Proofs")

SPECS = [
    ("TrV3V5Paired", "Erdos867TrV3V5Paired", "Erdos.Proofs.TrV3V4Data", "Erdos.Proofs.TrV3V4Tight", "Erdos867TrV3V4", "trv3v4", "tr_166729_302400.json", "trv3_c144"),
    ("TrV4V5Paired", "Erdos867TrV4V5Paired", "Erdos.Proofs.TrV4Data", "Erdos.Proofs.TrV4Tight", "Erdos867TrV4", "trv4", "tr_B5_left_FREE.json", "trv4_c153"),
    ("C15dV5Paired", "Erdos867C15dV5Paired", "Erdos.Proofs.C15dV4Data", "Erdos.Proofs.C15dV4Tight", "Erdos867C15dV4", "c15dv4", "c15d_min.json", "c15d_c103"),
    ("Sp29V5Paired", "Erdos867Sp29V5Paired", "Erdos.Proofs.Sp29Data", "Erdos.Proofs.Sp29Tight", "Erdos867Sp29", "sp29", "sp29_tr_b0_b2l.json", "sp29_c158"),
]


def emit_module(mod_name, ns, data_imp, tight_imp, data_ns, lemma_pfx, json_fn, thm_pfx):
    rows_in = load_rows(DATA / json_fn)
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

    info = []
    for ht, u, v, q, rm in merged:
        rset = set(rm)
        b1, b2 = single_disc(q, rset)
        info.append((ht, u, v, q, rset, len(rm), b1, b2, Fraction(b1 + b2, q), Fraction(len(rm), q)))

    paired_i = {}
    paired_h = set()
    pairs = []
    for i in range(new_split):
        _, u, v, pi, ri, ki, b1i, b2i, di_loss, dens_i = info[i]
        for h in range(new_split, len(info)):
            _, hu, hv, ph, rh, kh, b1h, b2h, dh_loss, dens_h = info[h]
            if hu == 2 * u and hv == 2 * v:
                L, K, b1p, b2p = coupled_disc(pi, ri, ph, rh)
                if L <= 16384:
                    save = (di_loss + dh_loss) - (Fraction(b1p + b2p, L) + 1)
                    if save > 0 and i not in paired_i and h not in paired_h:
                        paired_i[i] = (h, L, K, b1p, b2p, Fraction(b1p + b2p, L), Fraction(K, L))
                        paired_h.add(h)
                        pairs.append((i, h, L, K, b1p, b2p))

    eff_d = [info[i][9] for i in range(len(info))]
    tot_disc = Fraction(0)
    for i in range(len(info)):
        if i in paired_i:
            eff_d[i] = paired_i[i][6]
            tot_disc += paired_i[i][5]
        elif i in paired_h:
            eff_d[i] = Fraction(0)
        else:
            tot_disc += info[i][8]
    tele = Fraction(0)
    for i in range(len(info) - 1):
        if eff_d[i] > eff_d[i + 1]:
            vd = info[i][2].denominator
            tele += (eff_d[i] - eff_d[i + 1]) * Fraction(vd - 1, vd)
    tot = tot_disc + len(paired_i) + tele
    round_ceil = math.ceil(tot)
    C_new = d_del + round_ceil
    rho = sum(((info[i][2] - info[i][1]) * info[i][9] for i in range(len(info))), Fraction(0))
    n_tail = math.floor(Fraction(C_new) / (rho - Fraction(11, 20))) + 1

    pair_lines = ",\n".join(f"  ⟨{i}, {h}, {L}, {K}, {b1p}, {b2p}⟩" for (i, h, L, K, b1p, b2p) in pairs)
    lines = [
        "import Mathlib.Data.Real.Basic",
        "import Mathlib.Tactic.NormNum",
        "import Mathlib.Tactic.Linarith",
        "import Erdos.Proofs.IntervalDefs",
        "import Erdos.Proofs.IntervalCSF",
        "import Erdos.Proofs.IntervalPairCancel",
        f"import {data_imp}",
        f"import {tight_imp}",
        "",
        f"/-! # Coupled-Prefix Tight Error Bound for `{json_fn}` (`C = {C_new}`, `N_tail = {n_tail:,}`)",
        f"    ρ = {rho.numerator}/{rho.denominator} ({float(rho):.12f})",
        f"    D_del = {d_del}, pairs = {len(pairs)}, pairedDisc+pen+tele = {float(tot):.4f} ≤ {round_ceil}",
        "    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/",
        "",
        f"namespace {ns}",
        "",
        f"open Erdos867Interval Erdos867PairCancel {data_ns}",
        "",
        "def pairs : List PairSpec := [",
        pair_lines,
        "]",
        "",
        "theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide",
        "",
        f"private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ ({round_ceil} : ℝ) := by",
        "  unfold pairedDiscLoss pairedTeleLoss effSlope",
        "  rw [rows_len_ok]",
        "  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]",
        "  norm_num",
        "",
        f"theorem erdos867_{thm_pfx}_all :",
        "    ∀ N : ℕ,",
        "      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧",
        f"        ({rho.numerator} / {rho.denominator} : ℝ) * (N : ℝ) - {C_new} ≤ (A.card : ℝ) := by",
        "  intro N",
        "  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]",
        f"  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok {lemma_pfx}_p_le {lemma_pfx}_jp_le disc_all_ok depth1_ok pairs_valid_ok N",
        "  refine ⟨A, hsub, hcsf, ?_⟩",
        f"  rw [{lemma_pfx}_density_eq, type1_card_ok, type2_card_ok] at hbd",
        "  have hr := paired_loss_le",
        "  norm_num at hbd",
        "  linarith",
        "",
        f"theorem erdos867_{thm_pfx}_exceeds_11_20 :",
        f"    ∀ N : ℕ, {n_tail} ≤ N →",
        "      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧",
        "        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by",
        "  intro N hN",
        f"  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_{thm_pfx}_all N",
        "  refine ⟨A, hsub, hcsf, ?_⟩",
        f"  have hNR : ({n_tail} : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN",
        "  linarith",
        "",
        f"end {ns}",
        "",
    ]
    out_path = OUT / f"{mod_name}.lean"
    out_path.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out_path.name}: {len(pairs)} pairs, C={C_new}, N_tail={n_tail:,}")


def main():
    for s in SPECS:
        emit_module(*s)


if __name__ == "__main__":
    main()
