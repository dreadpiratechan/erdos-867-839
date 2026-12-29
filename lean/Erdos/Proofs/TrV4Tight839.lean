import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.TrV4Data
import Erdos.Proofs.TrV4Tight
import Erdos.Proofs.IntervalSCF

/-!
# Campaign IV Erdős #839 Theorem: `upperDensity ≥ 100043/181440`

Strictly exceeds `QL-0048` v3.0.0 (`166729/302400`), Jordi Lores (`1380992183/2508226560`),
and Freud (`19/36`).
-/

namespace Erdos839TrV4

open Erdos867Interval Erdos867TrV4 Erdos839Interval

theorem erdos839_v4_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (100043 / 181440 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) := by
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_of_interval_cert (Rceil := 79)
    hlen valid_ok pure_ok trv4_p_le trv4_jp_le disc_all_ok trv4_roundLoss_le
    (by rw [trv4_density_eq]; norm_num) (by rw [trv4_density_eq]; norm_num)
  rw [trv4_density_eq] at h4
  exact ⟨a, h1, h2, h3, h4⟩

theorem erdos839_v4_beats_v3 :
    (166729 / 302400 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (100043 / 181440 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) :=
  ⟨by norm_num, erdos839_v4_upper_density⟩

theorem erdos839_v4_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (100043 / 181440 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) :=
  ⟨by norm_num, erdos839_v4_upper_density⟩

end Erdos839TrV4
