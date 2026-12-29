import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.C15dV4Data

/-!
# Upgrade A Tightened Error Bound for `c15d` (`C: 118 → 110`, beating `C < 118`!)
-/

namespace Erdos867C15dV4

open Erdos867Interval

lemma c15dv4_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma c15dv4_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma c15dv4_density_eq : rowsDensity rows = (166379 / 302400 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma c15dv4_disc_tele_le : rowsDiscLoss rows discBounds + rowsTeleFloorLoss rows ≤ (34 : ℝ) := by
  unfold rowsDiscLoss rowsTeleFloorLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

/-- **Tightened `C = 110` theorem for `c15d` (down from v2.0.2's `C = 118`).** -/
theorem erdos867_c15d_c110_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 110 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_tele hlen valid_ok pure_ok c15dv4_p_le c15dv4_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [c15dv4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := c15dv4_disc_tele_le
  norm_num at hbd
  linarith

end Erdos867C15dV4
