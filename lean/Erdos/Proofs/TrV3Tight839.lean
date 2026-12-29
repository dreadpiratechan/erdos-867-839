import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.TrV3Data
import Erdos.Proofs.TrV3Tight
import Erdos.Proofs.IntervalSCF

/-!
# Tight-Framework Erdős #839 Theorems for Triple-Resonance `tr_166729_302400`

Instantiates `Erdos839Interval.erdos839_of_interval_cert` on `TrV3Data` (`18` rows,
`R_op ≤ 61`), proving `upperDensity (Set.range a) ≥ 166729/302400`, strictly exceeding
Freud (`19/36`), `c15d` (`166379/302400`), and Lores's finite bound (`1380992183/2508226560`).
-/

namespace Erdos839TrV3

open Erdos867Interval Erdos867TrV3 Erdos839Interval

theorem erdos839_v3_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (166729 / 302400 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) := by
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_of_interval_cert (Rceil := 61)
    hlen valid_ok pure_ok trv3_p_le trv3_jp_le disc_all_ok trv3_roundLoss_le
    (by rw [trv3_density_eq]; norm_num) (by rw [trv3_density_eq]; norm_num)
  rw [trv3_density_eq] at h4
  exact ⟨a, h1, h2, h3, h4⟩

theorem erdos839_v3_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (166729 / 302400 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) :=
  ⟨by norm_num, erdos839_v3_upper_density⟩

theorem erdos839_v3_exceeds_freud :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (19 / 36 : ℝ) < Erdos839V2.upperDensity (Set.range a) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_v3_upper_density
  exact ⟨a, h1, h2, h3, lt_of_lt_of_le (by norm_num) h4⟩

end Erdos839TrV3
