import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.Sp29R8Data
import Erdos.Proofs.Sp29R8Tight

/-! # Coupled-Prefix Tight Error Bound for `r8_sp29_b3l_p48.json` (`C = 154`)
    ρ = 599677/1088640 (0.550849684009), D_del_lean = 97, pairs = 2, pairedDisc+pen+tele = 56.2161 ≤ 57
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867Sp29R8V5Paired

open Erdos867Interval Erdos867PairCancel Erdos867Sp29R8

def pairs : List PairSpec := [
  ⟨7, 14, 720, 1415, 1840, 1930⟩,
  ⟨8, 15, 72, 140, 64, 148⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (57 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_sp29r8_c154_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (599677 / 1088640 : ℝ) * (N : ℝ) - 154 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok sp29r8_p_le sp29r8_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [sp29r8_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

theorem erdos867_sp29r8_c154_exceeds_11_20 :
    ∀ N : ℕ, 181244 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_sp29r8_c154_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (181244 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867Sp29R8V5Paired
