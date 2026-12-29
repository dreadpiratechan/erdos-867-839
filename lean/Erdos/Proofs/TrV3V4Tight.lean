import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.TrV3V4Data

/-!
# Upgrade A Tightened Error Bound for `tr_166729_302400` (`C: 169 → 160`, `N ≥ 118,299`)
-/

namespace Erdos867TrV3V4

open Erdos867Interval

lemma trv3v4_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma trv3v4_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma trv3v4_density_eq : rowsDensity rows = (166729 / 302400 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma trv3v4_disc_tele_le : rowsDiscLoss rows discBounds + rowsTeleFloorLoss rows ≤ (52 : ℝ) := by
  unfold rowsDiscLoss rowsTeleFloorLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

/-- **Tightened `C = 160` theorem for `tr_166729_302400` (down from v3.0.0's `C = 169`).** -/
theorem erdos867_trv3_c160_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 160 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_tele hlen valid_ok pure_ok trv3v4_p_le trv3v4_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [trv3v4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := trv3v4_disc_tele_le
  norm_num at hbd
  linarith

theorem erdos867_trv3_c160_exceeds_11_20 :
    ∀ N : ℕ, 118299 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_trv3_c160_all N
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (118299 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end Erdos867TrV3V4
