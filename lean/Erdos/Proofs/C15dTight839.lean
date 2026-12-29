import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.C15dData
import Erdos.Proofs.C15dTight
import Erdos.Proofs.IntervalSCF

/-!
# Tight-Framework Erdős #839 Theorems for `c15d` (`166379/302400`)

Instantiates `Erdos839Interval.erdos839_of_interval_cert` on `C15dData` (`16` rows,
`R_op = 313643/7560 ≤ 42`), proving `upperDensity (Set.range a) ≥ 166379/302400 > 19/36`.
-/

namespace Erdos839C15dTight

open Erdos867Interval Erdos867C15dTight Erdos839Interval

theorem erdos839_upper_density_166379_302400 :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (166379 / 302400 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) := by
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_of_interval_cert (Rceil := 42)
    hlen valid_ok pure_ok c15d_p_le c15d_jp_le disc_all_ok c15d_roundLoss_le
    (by rw [c15d_density_eq]; norm_num) (by rw [c15d_density_eq]; norm_num)
  rw [c15d_density_eq] at h4
  exact ⟨a, h1, h2, h3, h4⟩

theorem erdos839_exceeds_freud :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (19 / 36 : ℝ) < Erdos839V2.upperDensity (Set.range a) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_upper_density_166379_302400
  exact ⟨a, h1, h2, h3, lt_of_lt_of_le (by norm_num) h4⟩

end Erdos839C15dTight
