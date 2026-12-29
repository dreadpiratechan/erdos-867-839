import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.C15dV4Data
import Erdos.Proofs.C15dV4Tight

/-! # Coupled-Prefix Tight Error Bound for `c15d_min.json` (`C = 103`, `N_tail = 527,919`)
    ρ = 166379/302400 (0.550195105820)
    D_del = 76, pairs = 2, pairedDisc+pen+tele = 26.0216 ≤ 27
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867C15dV5Paired

open Erdos867Interval Erdos867PairCancel Erdos867C15dV4

def pairs : List PairSpec := [
  ⟨4, 9, 144, 286, 252, 68⟩,
  ⟨5, 10, 144, 284, 40, 348⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (27 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_c15d_c103_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 103 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok c15dv4_p_le c15dv4_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [c15dv4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

theorem erdos867_c15d_c103_exceeds_11_20 :
    ∀ N : ℕ, 527919 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_c15d_c103_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (527919 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867C15dV5Paired
