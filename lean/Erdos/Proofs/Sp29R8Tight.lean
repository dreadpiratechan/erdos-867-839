import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.Sp29R8Data

/-!
# Campaign V Round 8 Non-`1/5`-Spine Record (`r8_sp29_b3l_p48`)

Density: `599677/1088640 ≈ 0.550849684009`, `u_B3 = 29/144`, Upgrade A `C = 170`.
Strictly exceeds `QL-0048 v4.0.0` `sp29_tr_b0_b2l` (`3596333/6531840 ≈ 0.550584980649`)
and Jordi Lores (`1380992183/2508226560 ≈ 0.550585104641`).
ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos867Sp29R8

open Erdos867Interval

lemma sp29r8_p_le : ∀ r ∈ rows, r.p ≤ 16384 := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl <;>
    norm_num

lemma sp29r8_jp_le : ∀ i < splitIdx, jMax * (rows.getD i defaultRow).p ≤ 16384 := by
  have hall : (List.range splitIdx).all (fun i => decide (jMax * (rows.getD i defaultRow).p ≤ 16384)) = true := by
    decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall i hi

lemma sp29r8_density_eq : rowsDensity rows = (599677 / 1088640 : ℝ) := by
  unfold rowsDensity
  rw [rows_len_ok]
  norm_num [rows, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma sp29r8_disc_tele_le : rowsDiscLoss rows discBounds + rowsTeleFloorLoss rows ≤ (73 : ℝ) := by
  unfold rowsDiscLoss rowsTeleFloorLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

lemma sp29r8_roundLoss_le : rowsRoundLoss rows discBounds ≤ (85 : ℝ) := by
  unfold rowsRoundLoss
  rw [rows_len_ok]
  norm_num [rows, discBounds, defaultRow, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_eq_getElem?_getD]

theorem erdos867_sp29r8_tight_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (599677 / 1088640 : ℝ) * (N : ℝ) - 170 ≤ (A.card : ℝ) := by
  intro N
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨A, hsub, hcsf, hbd⟩ := erdos867_tight_tele hlen valid_ok pure_ok sp29r8_p_le sp29r8_jp_le disc_all_ok depth1_ok N
  refine ⟨A, hsub, hcsf, ?_⟩
  rw [sp29r8_density_eq, type1_card_ok, type2_card_ok] at hbd
  have hr := sp29r8_disc_tele_le
  norm_num at hbd
  linarith

theorem erdos867_sp29r8_beats_sp29v4 :
    (3596333 / 6531840 : ℝ) < (599677 / 1088640 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (599677 / 1088640 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨170, fun N _ => erdos867_sp29r8_tight_all N⟩⟩

theorem erdos867_sp29r8_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (599677 / 1088640 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (599677 / 1088640 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  ⟨by norm_num, ⟨170, fun N _ => erdos867_sp29r8_tight_all N⟩⟩

end Erdos867Sp29R8
