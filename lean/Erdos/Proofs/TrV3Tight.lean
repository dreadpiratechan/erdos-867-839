import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.TrV3Data

/-!
# Tight-Error Erdős #867 Theorems for Triple-Resonance `tr_166729_302400` (`C = 169`)

Proves with ZERO `sorry`, ZERO `native_decide`, and ZERO custom axioms:
1. `erdos867_v3_tight_all`: for ALL `N : ℕ`,
     `∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧ (166729 / 302400) * N - 169 ≤ |A|`
2. `erdos867_v3_tight`: same for `1 ≤ N`
3. `erdos867_v3_exceeds_11_20`: for ALL `N ≥ 124,953`, `20 * |A| > 11 * N`
4. `erdos867_v3_beats_c15d`: strictly beats `QL-0048` v2 (`166379 / 302400`)
5. `erdos867_v3_beats_lores`: strictly beats Jordi Lores (`1380992183 / 2508226560`)
6. `erdos867_v3_exceeds_coppersmith_phillips`: strictly beats `13 / 24` with explicit `C = 169`.
-/

namespace Erdos867TrV3

open Erdos867Interval

lemma trv3_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma trv3_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma trv3_density_eq : rowsDensity rows = (166729 / 302400 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma trv3_roundLoss_le : rowsRoundLoss rows discBounds ≤ (61 : ℝ) := by
  unfold rowsRoundLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

/-- **Main Tight Finite Theorem for all `N : ℕ` including `N = 0` (`C = 169`).** -/
theorem erdos867_v3_tight_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 169 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight hlen valid_ok pure_ok trv3_p_le trv3_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [trv3_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := trv3_roundLoss_le
  norm_num at hbd
  linarith

/-- **Main Tight Finite Theorem for `N ≥ 1` (`C = 169`).** -/
theorem erdos867_v3_tight :
    ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 169 ≤ (A.card : ℝ) :=
  fun N _ => erdos867_v3_tight_all N

/-- **Explicit `f(N) > 11N/20` for every integer `N ≥ 124,953` (pure Lean, no external cover).** -/
theorem erdos867_v3_exceeds_11_20 :
    ∀ N : ℕ, 124953 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_v3_tight N (by omega)
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (124953 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- **Strictly beats `c15d` (`166379/302400`, `QL-0048` v2.0.2).** -/
theorem erdos867_v3_beats_c15d :
    (166379 / 302400 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨169, erdos867_v3_tight⟩⟩

/-- **Strictly beats Jordi Lores's reported finite bound (`1380992183/2508226560`).** -/
theorem erdos867_v3_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨169, erdos867_v3_tight⟩⟩

/-- **Improves Coppersmith–Phillips `13/24` with explicit `C = 169`.** -/
theorem erdos867_v3_exceeds_coppersmith_phillips :
    (13 / 24 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨169, erdos867_v3_tight⟩⟩

end Erdos867TrV3
