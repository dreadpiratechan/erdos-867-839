import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.C15dData

/-!
# Tight-Error Erdős #867 Theorems for `c15d` (`166379/302400`, `C = 118`)

Proves with ZERO `sorry`, ZERO `native_decide`, and ZERO custom axioms:
1. `erdos867_tight_118`: for ALL `N : ℕ`, `1 ≤ N → ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧ (166379/302400) * N - 118 ≤ |A|`
2. `erdos867_exceeds_11_20_from_604801`: for ALL `N ≥ 604,801`, `20 * |A| > 11 * N`
3. `erdos867_exceeds_coppersmith_phillips`: beats `13/24` with explicit `C = 118`.
-/

namespace Erdos867C15dTight

open Erdos867Interval

lemma c15d_p_le : ∀ r ∈ rows, r.p ≤ 4096 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma c15d_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 4096 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 4096)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma c15d_density_eq : rowsDensity rows = (166379 / 302400 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma c15d_roundLoss_le : rowsRoundLoss rows discBounds ≤ (42 : ℝ) := by
  unfold rowsRoundLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

/-- **Main Tight Finite Theorem for all `N : ℕ` including `N = 0` (`C = 118`).** -/
theorem erdos867_tight_118_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 118 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight hlen valid_ok pure_ok c15d_p_le c15d_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [c15d_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := c15d_roundLoss_le
  norm_num at hbd
  linarith

/-- **Main Tight Finite Theorem (`C = 118`, 304,657× tighter than v1.0.0's `35,949,576`).** -/
theorem erdos867_tight_118 :
    ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 118 ≤ (A.card : ℝ) :=
  fun N _ => erdos867_tight_118_all N

/-- **Explicit `f(N) > 11N/20` for every integer `N ≥ 604,801`.** -/
theorem erdos867_exceeds_11_20_from_604801 :
    ∀ N : ℕ, 604801 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_118 N (by omega)
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (604801 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- **Improves Coppersmith–Phillips `13/24` with explicit `C = 118`.** -/
theorem erdos867_exceeds_coppersmith_phillips :
    (13 / 24 : ℝ) < (166379 / 302400 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨118, erdos867_tight_118⟩⟩

end Erdos867C15dTight
