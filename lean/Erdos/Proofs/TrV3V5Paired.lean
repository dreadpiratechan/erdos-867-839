import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.TrV3V4Data
import Erdos.Proofs.TrV3V4Tight

/-! # Coupled-Prefix Tight Error Bound for `tr_166729_302400.json` (`C = 144`, `N_tail = 106,469`)
    ρ = 166729/302400 (0.551352513228)
    D_del = 108, pairs = 2, pairedDisc+pen+tele = 35.9196 ≤ 36
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867TrV3V5Paired

open Erdos867Interval Erdos867PairCancel Erdos867TrV3V4

def pairs : List PairSpec := [
  ⟨6, 11, 864, 1636, 2768, 3920⟩,
  ⟨7, 12, 144, 284, 40, 348⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (36 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_trv3_c144_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 144 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok trv3v4_p_le trv3v4_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [trv3v4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

theorem erdos867_trv3_c144_exceeds_11_20 :
    ∀ N : ℕ, 106469 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_trv3_c144_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (106469 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867TrV3V5Paired
