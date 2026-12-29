import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalPairCancel
import Erdos.Proofs.TrV4Data
import Erdos.Proofs.TrV4Tight

/-! # Coupled-Prefix Tight Error Bound for `tr_B5_left_FREE.json` (`C = 153`, `N_tail = 110,599`)
    ρ = 100043/181440 (0.551383377425)
    D_del = 111, pairs = 3, pairedDisc+pen+tele = 41.9428 ≤ 42
    ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`. -/

namespace Erdos867TrV4V5Paired

open Erdos867Interval Erdos867PairCancel Erdos867TrV4

def pairs : List PairSpec := [
  ⟨6, 12, 864, 1636, 2768, 3920⟩,
  ⟨7, 13, 720, 1418, 1384, 1554⟩,
  ⟨8, 14, 144, 284, 40, 348⟩
]

theorem pairs_valid_ok : checkPairsValid rows pairs = true := by decide

private lemma paired_loss_le : pairedDiscLoss rows discBounds pairs + pairedTeleLoss rows pairs ≤ (42 : ℝ) := by
  unfold pairedDiscLoss pairedTeleLoss effSlope
  rw [rows_len_ok]
  simp [rows, discBounds, pairs, defaultRow, Finset.sum_range_succ, List.getD_eq_getElem?_getD, nat_beq_eq]
  norm_num

theorem erdos867_trv4_c153_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - 153 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_paired hlen valid_ok pure_ok trv4_p_le trv4_jp_le disc_all_ok depth1_ok pairs_valid_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [trv4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := paired_loss_le
  norm_num at hbd
  linarith

theorem erdos867_trv4_c153_exceeds_11_20 :
    ∀ N : ℕ, 110599 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_trv4_c153_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (110599 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867TrV4V5Paired
