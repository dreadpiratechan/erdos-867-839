import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.TrV4Data

/-!
# Campaign IV Champion: `tr_B5_left_FREE` (`100043/181440`, Upgrade A `C = 180`)

ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`, ZERO custom axioms.
Strictly surpasses live `QL-0048` v3.0.0 (`166729/302400`) by `+1/32400` and
Jordi Lores's reported finite bound (`1380992183/2508226560`) by `+0.000798273`.
-/

namespace Erdos867TrV4

open Erdos867Interval

lemma trv4_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

lemma trv4_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma trv4_density_eq : rowsDensity rows = (100043 / 181440 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma trv4_disc_tele_le : rowsDiscLoss rows discBounds + rowsTeleFloorLoss rows ≤ (69 : ℝ) := by
  unfold rowsDiscLoss rowsTeleFloorLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma trv4_roundLoss_le : rowsRoundLoss rows discBounds ≤ (79 : ℝ) := by
  unfold rowsRoundLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

/-- **Main Campaign IV Finite Theorem for ALL `N : ℕ` (`C = 180` via Upgrade A telescoping).** -/
theorem erdos867_v4_tight_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - 180 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_tele hlen valid_ok pure_ok trv4_p_le trv4_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [trv4_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := trv4_disc_tele_le
  norm_num at hbd
  linarith

theorem erdos867_v4_tight :
    ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - 180 ≤ (A.card : ℝ) :=
  fun N _ => erdos867_v4_tight_all N

theorem erdos867_v4_exceeds_11_20 :
    ∀ N : ℕ, 130117 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_v4_tight N (by omega)
  refine ⟨A, hsub, hcsf, ?_⟩
  have hNR : (130117 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

theorem erdos867_v4_beats_v3 :
    (166729 / 302400 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨180, erdos867_v4_tight⟩⟩

theorem erdos867_v4_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨180, erdos867_v4_tight⟩⟩

end Erdos867TrV4
