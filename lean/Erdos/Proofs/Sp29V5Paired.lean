import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.Sp29Data
import Erdos.Proofs.Sp29Tight

/-! # Coupled-Prefix Tight Error Bound for `sp29_tr_b0_b2l.json` (`C = 158`, `N_tail = 270,095`)
    ρ = 3596333/6531840 (0.550584980649)
    D_del = 94, pairs = 1, pairedDisc+pen+tele = 63.0136 ≤ 64
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867Sp29V5Paired

open Erdos867Interval Erdos867PairCancel Erdos867Sp29

def pairs : List PairSpec := [
  ⟨7, 13, 72, 140, 64, 148⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (64 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_sp29_c158_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (3596333 / 6531840 : ℝ) * (N : ℝ) - 158 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok sp29_p_le sp29_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [sp29_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

theorem erdos867_sp29_c158_exceeds_11_20 :
    ∀ N : ℕ, 270095 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_sp29_c158_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (270095 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867Sp29V5Paired
