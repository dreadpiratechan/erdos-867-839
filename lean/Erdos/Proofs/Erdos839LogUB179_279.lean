import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839LogUB64_99
import Erdos.Proofs.LogUB179C3_34
import Erdos.Proofs.LogUB179C3_70
import Erdos.Proofs.LogUB179C3_257
import Erdos.Proofs.LogUB179C3_278

/-!
# Campaign VI Flagship 5-Core `L6` Theorem: `δ̄_log(A) ≤ 179 / 279`

Unconditionally proves that for **every** strictly increasing positive
`Erdos839V2.SumOfConsecutiveFree` sequence `a : ℕ → ℕ`:

  `limsup_{N → ∞} (1 / log N) * ∑_{a_n ≤ N} (1 / a_n) ≤ 179 / 279  (≈ 0.64157706)`

Combines 5 pure-`Prop` DRAT→Lean UNSAT cores with exact weights summing to `1`
(cleared denominator `252`):
- `c3_14`  (`50 / 252 = 25 / 126`)
- `c3_34`  (`55 / 252`)
- `c3_70`  (`24 / 252 = 2 / 21`)
- `c3_257` (`85 / 252`)
- `c3_278` (`38 / 252 = 19 / 126`)

Exact weighted cost bound mod `24`: `≤ 6696 = 252 * (186 / 7)`, so
`liminf L_{D_2} ≥ 252 / 6696 = 7 / 186`, yielding `(2 / 3) * (1 - 7 / 186) = 179 / 279`.

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

open Filter Set Finset Real

namespace Erdos839LogUB179_279

private def costCore (pairs : Finset (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ∑ p ∈ pairs.filter (fun p => r % p.1 = p.2 % p.1), p.1

private def totalCost252 (r : ℕ) : ℕ :=
  50 * costCore Erdos839LogUB64_99.cPairs_c3_14 r +
  55 * costCore LogUB179C3_34.cPairs_c3_34 r +
  24 * costCore LogUB179C3_70.cPairs_c3_70 r +
  85 * costCore LogUB179C3_257.cPairs_c3_257 r +
  38 * costCore LogUB179C3_278.cPairs_c3_278 r

private lemma totalCost252_le_6696_fin : ∀ k : Fin 24, totalCost252 k.val ≤ 6696 := by decide

private lemma costCore_mod24 (pairs : Finset (ℕ × ℕ)) (hdvd : ∀ p ∈ pairs, p.1 ∣ 24) (y : ℕ) :
    costCore pairs y = costCore pairs (y % 24) := by
  unfold costCore
  congr 1; ext p; simp only [Finset.mem_filter]; constructor
  · rintro ⟨hp, heq⟩; refine ⟨hp, by rwa [Nat.mod_mod_of_dvd y (hdvd p hp)]⟩
  · rintro ⟨hp, heq⟩; refine ⟨hp, by rwa [Nat.mod_mod_of_dvd y (hdvd p hp)] at heq⟩

private lemma totalCost252_le_6696 (y : ℕ) : totalCost252 y ≤ 6696 := by
  unfold totalCost252
  rw [costCore_mod24 _ (by decide) y,
      costCore_mod24 _ LogUB179C3_34.c3_34_dvd24 y,
      costCore_mod24 _ LogUB179C3_70.c3_70_dvd24 y,
      costCore_mod24 _ LogUB179C3_257.c3_257_dvd24 y,
      costCore_mod24 _ LogUB179C3_278.c3_278_dvd24 y]
  exact totalCost252_le_6696_fin ⟨y % 24, Nat.mod_lt y (by norm_num)⟩

open Classical in
private lemma core_sum_bound (a : ℕ → ℕ)
    (pairs : Finset (ℕ × ℕ))
    (hbounds : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 20)
    (hhit : ∀ q : ℕ, 1 ≤ q → ∃ p ∈ pairs, p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a)
    (N : ℕ) (hN : 48 ≤ N) :
    ∑ q ∈ Finset.Icc 1 ((N - 20) / 12), (1 : ℝ) / (q : ℝ) ≤
      (∑ y ∈ (Finset.Icc 1 N).filter (fun y => y ∈ Erdos839LogUB64_99.D2 a),
        (costCore pairs y : ℝ) / (y : ℝ)) +
      2 * (∑ p ∈ pairs, (p.2 : ℝ)) := by
  let Q := Finset.Icc 1 ((N - 20) / 12)
  let DY := (Finset.Icc 1 N).filter (fun y => y ∈ Erdos839LogUB64_99.D2 a)
  have hq_step : ∀ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
      ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
        ((p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    obtain ⟨p, hp_mem, hpD⟩ := hhit q hq1
    have hp1_pos : 1 ≤ p.1 := (hbounds p hp_mem).1
    have hq_R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hy_R : (0 : ℝ) < ((p.1 * q + p.2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < p.1 * q + p.2)
    have hineq : (1 : ℝ) / (q : ℝ) ≤
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) := by
      have hsub : (1 : ℝ) / (q : ℝ) - (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) =
          (p.2 : ℝ) / ((q : ℝ) * ((p.1 * q + p.2 : ℕ) : ℝ)) := by
        push_cast; field_simp [ne_of_gt hq_R, ne_of_gt hy_R]; ring
      have hle_den : (q : ℝ) * (q : ℝ) ≤ (q : ℝ) * ((p.1 * q + p.2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by nlinarith : q ≤ p.1 * q + p.2)) (le_of_lt hq_R)
      linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg p.2) (by positivity) hle_den]
    exact le_trans hineq (Finset.single_le_sum
      (f := fun p : ℕ × ℕ => (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)))
      (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨hp_mem, hpD⟩))
  have hsum_q : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) +
      (∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
    calc ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
            ((p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hq_step
      _ = (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
            (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) +
          (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
            (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _; exact Finset.sum_add_distrib
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
  have herr_le : ∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) ≤
      2 * (∑ p ∈ pairs, (p.2 : ℝ)) := by
    have hswap : ∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) =
        (∑ p ∈ pairs, (p.2 : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [hswap]
    have hnn : 0 ≤ ∑ p ∈ pairs, (p.2 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith [Erdos839LogUB64_99.harmonic_sq_le_two ((N - 20) / 12)]
  have hmain_le : (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) ≤
      ∑ y ∈ DY, (costCore pairs y : ℝ) / (y : ℝ) := by
    have hsub_y : ∀ q ∈ Q, ∀ p ∈ pairs, p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a → p.1 * q + p.2 ∈ DY := by
      intro q hq p hp hD
      have hq_bd := Finset.mem_Icc.mp hq
      have hp_bd := hbounds p hp
      have h12 : 12 * ((N - 20) / 12) ≤ N - 20 := Nat.mul_div_le (N - 20) 12
      have hle_N : p.1 * q + p.2 ≤ N := by
        calc p.1 * q + p.2 ≤ 12 * ((N - 20) / 12) + 20 :=
              Nat.add_le_add (Nat.mul_le_mul hp_bd.2.1 hq_bd.2) hp_bd.2.2
          _ ≤ N := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle_N⟩, hD⟩
    have h1 : ∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) =
        ∑ p ∈ pairs, ∑ q ∈ Q.filter (fun q => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) := by
      calc _ = ∑ q ∈ Q, ∑ p ∈ pairs, if p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a then (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_filter]
        _ = ∑ p ∈ pairs, ∑ q ∈ Q, if p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a then (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) else 0 :=
            Finset.sum_comm
        _ = _ := by apply Finset.sum_congr rfl; intro p _; rw [← Finset.sum_filter]
    rw [h1]
    have h2 : ∑ p ∈ pairs, ∑ q ∈ Q.filter (fun q => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) ≤
        ∑ p ∈ pairs, ∑ y ∈ DY.filter (fun y => y % p.1 = p.2 % p.1), (p.1 : ℝ) / (y : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1_pos : 1 ≤ p.1 := (hbounds p hp).1
      have hinj : Set.InjOn (fun q : ℕ => p.1 * q + p.2) (Q.filter (fun q => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a) : Set ℕ) :=
        fun q1 _ q2 _ heq => Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel heq)
      have himg_sub : (Q.filter (fun q => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a)).image (fun q => p.1 * q + p.2) ⊆
          DY.filter (fun y => y % p.1 = p.2 % p.1) := by
        intro y hy; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hqQ, hqD⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hsub_y q hqQ p hp hqD, by rw [Nat.mul_add_mod]⟩
      calc _ = ∑ y ∈ (Q.filter (fun q => p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a)).image (fun q => p.1 * q + p.2), (p.1 : ℝ) / (y : ℝ) :=
            (Finset.sum_image (f := fun y : ℕ => (p.1 : ℝ) / (y : ℝ)) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    have h3 : ∑ p ∈ pairs, ∑ y ∈ DY.filter (fun y => y % p.1 = p.2 % p.1), (p.1 : ℝ) / (y : ℝ) =
        ∑ y ∈ DY, (costCore pairs y : ℝ) / (y : ℝ) := by
      calc _ = ∑ p ∈ pairs, ∑ y ∈ DY, if y % p.1 = p.2 % p.1 then (p.1 : ℝ) / (y : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
        _ = ∑ y ∈ DY, ∑ p ∈ pairs, if y % p.1 = p.2 % p.1 then (p.1 : ℝ) / (y : ℝ) else 0 :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.sum_filter]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            congr 1; unfold costCore; push_cast; rfl
    linarith
  linarith

open Classical in
/-- **FLAGSHIP 5-CORE `L6` THEOREM (Unconditional, Zero Axioms):**
    Every strictly increasing positive `Erdos839V2.SumOfConsecutiveFree` sequence satisfies
    `δ̄_log(A) ≤ 179 / 279` (`≈ 0.64157706`, `13.0×` Coppersmith–Phillips margin below `2/3`). -/
theorem erdos839_upper_log_density_le_179_279 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    Filter.limsup (fun N : ℕ =>
      (∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop ≤ (179 / 279 : ℝ) := by
  have hD2_lb : ∀ N : ℕ, 48 ≤ N →
      (7 / 186 : ℝ) * Real.log (N : ℝ) - (62617 + 252 * Real.log 48) / 6696 ≤
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => y ∈ Erdos839LogUB64_99.D2 a), (1 : ℝ) / (y : ℝ) := by
    intro N hN
    let DY := (Finset.Icc 1 N).filter (fun y => y ∈ Erdos839LogUB64_99.D2 a)
    have b1 := core_sum_bound a Erdos839LogUB64_99.cPairs_c3_14 (by decide)
      (Erdos839LogUB64_99.l6_hit_d2_c3_14 a hpos hmono hsocf) N hN
    have b2 := core_sum_bound a LogUB179C3_34.cPairs_c3_34 LogUB179C3_34.c3_34_bounds
      (LogUB179C3_34.l6_hit_d2_c3_34 a hpos hmono hsocf) N hN
    have b3 := core_sum_bound a LogUB179C3_70.cPairs_c3_70 LogUB179C3_70.c3_70_bounds
      (LogUB179C3_70.l6_hit_d2_c3_70 a hpos hmono hsocf) N hN
    have b4 := core_sum_bound a LogUB179C3_257.cPairs_c3_257 LogUB179C3_257.c3_257_bounds
      (LogUB179C3_257.l6_hit_d2_c3_257 a hpos hmono hsocf) N hN
    have b5 := core_sum_bound a LogUB179C3_278.cPairs_c3_278 LogUB179C3_278.c3_278_bounds
      (LogUB179C3_278.l6_hit_d2_c3_278 a hpos hmono hsocf) N hN
    have hs1 : (∑ p ∈ Erdos839LogUB64_99.cPairs_c3_14, (p.2 : ℝ)) = 129 := by
      have : (∑ p ∈ Erdos839LogUB64_99.cPairs_c3_14, p.2) = 129 := by decide
      exact_mod_cast this
    have hs2 : (∑ p ∈ LogUB179C3_34.cPairs_c3_34, (p.2 : ℝ)) = 127 := by
      exact_mod_cast LogUB179C3_34.c3_34_p2_sum
    have hs3 : (∑ p ∈ LogUB179C3_70.cPairs_c3_70, (p.2 : ℝ)) = 138 := by
      exact_mod_cast LogUB179C3_70.c3_70_p2_sum
    have hs4 : (∑ p ∈ LogUB179C3_257.cPairs_c3_257, (p.2 : ℝ)) = 119 := by
      exact_mod_cast LogUB179C3_257.c3_257_p2_sum
    have hs5 : (∑ p ∈ LogUB179C3_278.cPairs_c3_278, (p.2 : ℝ)) = 117 := by
      exact_mod_cast LogUB179C3_278.c3_278_p2_sum
    rw [hs1] at b1; rw [hs2] at b2; rw [hs3] at b3; rw [hs4] at b4; rw [hs5] at b5
    have hcomb : (252 : ℝ) * ∑ q ∈ Finset.Icc 1 ((N - 20) / 12), (1 : ℝ) / (q : ℝ) ≤
        (∑ y ∈ DY, (totalCost252 y : ℝ) / (y : ℝ)) + 62617 := by
      have hsum_eq :
          50 * (∑ y ∈ DY, (costCore Erdos839LogUB64_99.cPairs_c3_14 y : ℝ) / (y : ℝ)) +
          55 * (∑ y ∈ DY, (costCore LogUB179C3_34.cPairs_c3_34 y : ℝ) / (y : ℝ)) +
          24 * (∑ y ∈ DY, (costCore LogUB179C3_70.cPairs_c3_70 y : ℝ) / (y : ℝ)) +
          85 * (∑ y ∈ DY, (costCore LogUB179C3_257.cPairs_c3_257 y : ℝ) / (y : ℝ)) +
          38 * (∑ y ∈ DY, (costCore LogUB179C3_278.cPairs_c3_278 y : ℝ) / (y : ℝ)) =
          ∑ y ∈ DY, (totalCost252 y : ℝ) / (y : ℝ) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y _
        unfold totalCost252; push_cast; ring
      have hb1' := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 50)
      have hb2' := mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 55)
      have hb3' := mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ 24)
      have hb4' := mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ 85)
      have hb5' := mul_le_mul_of_nonneg_left b5 (by norm_num : (0 : ℝ) ≤ 38)
      linarith
    have hcost_bd : ∑ y ∈ DY, (totalCost252 y : ℝ) / (y : ℝ) ≤
        (6696 : ℝ) * ∑ y ∈ DY, (1 : ℝ) / (y : ℝ) := by
      calc _ ≤ ∑ y ∈ DY, (6696 : ℝ) / (y : ℝ) :=
            Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_right
              (by exact_mod_cast totalCost252_le_6696 y) (Nat.cast_nonneg _)
        _ = (6696 : ℝ) * ∑ y ∈ DY, (1 : ℝ) / (y : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    have hh := Erdos839LogUB64_99.harmonic_ge_log ((N - 20) / 12) (by omega)
    have hlog_ge : Real.log (N : ℝ) - Real.log 48 ≤ Real.log (((N - 20) / 12 + 1 : ℕ) : ℝ) := by
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [← Real.log_div (ne_of_gt hNR_pos) (by norm_num)]
      have hnat : N ≤ 48 * ((N - 20) / 12 + 1) := by omega
      have hR : (N : ℝ) ≤ 48 * (((N - 20) / 12 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      exact Real.log_le_log (div_pos hNR_pos (by norm_num)) (by linarith)
    linarith
  have h := Erdos839LogUB64_99.upper_log_density_of_D2_lb a hpos hmono hsocf (7 / 186)
    ((62617 + 252 * Real.log 48) / 6696) (by norm_num) (by norm_num) hD2_lb
  linarith

end Erdos839LogUB179_279
