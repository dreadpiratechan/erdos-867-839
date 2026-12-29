import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Sp29R8Data
import Erdos.Proofs.Sp29R8Tight
import Erdos.Proofs.IntervalSCF

/-!
# Campaign V Round 8 Non-`1/5`-Spine Erdős #839 Theorem (`r8_sp29_b3l_p48`)

`upperDensity ≥ 599677/1088640 ≈ 0.550849684009`.
ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos839Sp29R8

open Erdos867Interval Erdos867Sp29R8 Erdos839Interval

theorem erdos839_sp29r8_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      (599677 / 1088640 : ℝ) ≤ Erdos839V2.upperDensity (Set.range a) := by
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_of_interval_cert (Rceil := 85)
    hlen valid_ok pure_ok sp29r8_p_le sp29r8_jp_le disc_all_ok sp29r8_roundLoss_le
    (by rw [sp29r8_density_eq]; norm_num) (by rw [sp29r8_density_eq]; norm_num)
  rw [sp29r8_density_eq] at h4
  exact ⟨a, h1, h2, h3, h4⟩

end Erdos839Sp29R8
