import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.R6eU16Data

/-!
# Campaign V Round 6 Record at `u_0 = 1/6` (`r6e_u16_best`)

Density: `941/1728 ≈ 0.544560185185`, `u_min = 1/6`, Upgrade A `C = 79`.
Strictly exceeds `rec_16` (`235/432 ≈ 0.543981481481`) by `+1/1728`.
ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos867R6eU16

open Erdos867Interval

lemma r6e_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma r6e_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma r6e_density_eq : rowsDensity rows = (941 / 1728 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma r6e_disc_tele_le : rowsDiscLoss rows discBounds + rowsTeleFloorLoss rows ≤ (35 : ℝ) := by
  unfold rowsDiscLoss rowsTeleFloorLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

theorem erdos867_r6e_tight_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (941 / 1728 : ℝ) * (N : ℝ) - 79 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_tele hlen valid_ok pure_ok r6e_p_le r6e_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [r6e_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := r6e_disc_tele_le
  norm_num at hbd
  linarith

theorem erdos867_r6e_beats_rec16 :
    (235 / 432 : ℝ) < (941 / 1728 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (941 / 1728 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨79, fun N _ => erdos867_r6e_tight_all N⟩⟩

end Erdos867R6eU16
