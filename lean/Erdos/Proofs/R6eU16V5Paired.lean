import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.R6eU16Data
import Erdos.Proofs.R6eU16Tight

/-! # Coupled-Prefix Tight Error Bound for `r6e_u16_best.json` (`C = 67`)
    ρ = 941/1728 (0.544560185185), D_del_lean = 44, pairs = 4, pairedDisc+pen+tele = 22.8019 ≤ 23
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867R6eU16V5Paired

open Erdos867Interval Erdos867PairCancel Erdos867R6eU16

def pairs : List PairSpec := [
  ⟨3, 10, 108, 212, 196, 12⟩,
  ⟨4, 11, 108, 212, 92, 124⟩,
  ⟨5, 12, 36, 68, 60, 44⟩,
  ⟨6, 13, 12, 20, 12, 20⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (23 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_r6e_c67_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (941 / 1728 : ℝ) * (N : ℝ) - 67 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok r6e_p_le r6e_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [r6e_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

end Erdos867R6eU16V5Paired
