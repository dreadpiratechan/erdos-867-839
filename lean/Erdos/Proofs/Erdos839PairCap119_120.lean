import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839LogUB64_99
import Erdos.Proofs.LogUB179C3_257

/-!
# Campaign VI — All-`N` Natural-Density Pair Cap `119 / 120`

Compact wrapper importing the pure-`Prop` `c3_257` `D_2`-hit core (`LogUB179C3_257`),
where `max_{r < 24} mult(r) = 10` over `L = 12` (`10 * 12 = 120`).

Proves unconditionally for every strictly increasing positive
`Erdos839V2.SumOfConsecutiveFree` sequence `a : ℕ → ℕ` and every `N : ℕ`:

  `120 * (|A ∩ [1, N]| + |A ∩ [1, N/2]|) ≤ 119 * N + 151`

strictly improving Wave 3's `131 / 132` (`Erdos839LogUB64_99.erdos839_pair_sum_cap_131_132`).

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

open Finset Erdos839LogUB64_99 LogUB179C3_257

namespace Erdos839PairCap119_120

private lemma c3_257_mult_le_10 : ∀ r : Fin 24,
    (cPairs_c3_257.filter (fun p => r.val % p.1 = p.2 % p.1)).card ≤ 10 := by decide

open Classical in
/-- **All-`N` Natural-Density Pair Cap `119 / 120` (Unconditional, Zero Axioms):**
    Every strictly increasing positive `Erdos839V2.SumOfConsecutiveFree` sequence satisfies
    `120 * (|A ∩ [1, N]| + |A ∩ [1, N/2]|) ≤ 119 * N + 151` for every `N : ℕ`. -/
theorem erdos839_pair_sum_cap_119_120 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (N : ℕ) :
    120 * (((Finset.Icc 1 N).filter (fun y => y ∈ Set.range a)).card +
           ((Finset.Icc 1 (N / 2)).filter (fun y => y ∈ Set.range a)).card) ≤
      119 * N + 151 := by
  let AN := (Finset.Icc 1 N).filter (fun y => y ∈ Set.range a)
  let AH := (Finset.Icc 1 (N / 2)).filter (fun y => y ∈ Set.range a)
  let TN := (Finset.Icc 1 N).filter (fun y => y ∈ T2 a)
  let DN := (Finset.Icc 1 N).filter (fun y => y ∈ D2 a)
  have hT2_disj_A : ∀ y, y ∈ Set.range a → y ∉ T2 a := by
    intro y ⟨i, hi⟩ ⟨j, hj⟩
    have hlt : j + 1 < i := hmono.lt_iff_lt.mp (by have := hpos j; omega)
    have hsum : ∑ l ∈ Finset.Icc j (j + 1), a l = a j + a (j + 1) := by
      rw [show Finset.Icc j (j + 1) = {j, j + 1} by ext l; simp; omega, Finset.sum_pair (by omega)]
    exact hsocf i j (j + 1) (by omega) hlt (hi.trans (hj.symm.trans hsum.symm))
  have hpart_card : AN.card + TN.card + DN.card = N := by
    have hd1 : Disjoint AN TN := Finset.disjoint_left.mpr fun y h1 h2 =>
      hT2_disj_A y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (AN ∪ TN) DN := Finset.disjoint_left.mpr fun y h1 h2 => by
      have hd := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hA | hT
      · exact hd.2.1 (Finset.mem_filter.mp hA).2
      · exact hd.2.2 (Finset.mem_filter.mp hT).2
    have hu : AN ∪ TN ∪ DN = Finset.Icc 1 N := by
      ext y; constructor
      · intro hy
        rcases Finset.mem_union.mp hy with h1 | hD
        · rcases Finset.mem_union.mp h1 with hA | hT
          · exact (Finset.mem_filter.mp hA).1
          · exact (Finset.mem_filter.mp hT).1
        · exact (Finset.mem_filter.mp hD).1
      · intro hy
        by_cases hA : y ∈ Set.range a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hA⟩))
        · by_cases hT : y ∈ T2 a
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hT⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, (Finset.mem_Icc.mp hy).1, hA, hT⟩)
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu, Nat.card_Icc]
    omega
  have hAH_le : AH.card ≤ TN.card + 1 := by
    let S := (Finset.range (N / 2)).filter (fun i => a i ≤ N / 2)
    have hAH_eq : AH.card = S.card := by
      have himg : S.image a = AH := by
        ext y; constructor
        · intro hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos i, (Finset.mem_filter.mp hi).2⟩, ⟨i, rfl⟩⟩
        · intro hy; obtain ⟨hyI, ⟨i, rfl⟩⟩ := Finset.mem_filter.mp hy
          have hle := (Finset.mem_Icc.mp hyI).2
          have hiN : i < N / 2 := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans (strictMono_add_one_le hpos hmono i) hle)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hle⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hmono.injective]
    rw [hAH_eq]
    by_cases hS : S.card ≤ 1
    · omega
    · have hS_eq : S = Finset.range S.card := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_range]; constructor
        · rintro ⟨_, hle⟩
          have hsub : Finset.range (i + 1) ⊆ S := fun j hj => by
            have hj_le : j ≤ i := by have := Finset.mem_range.mp hj; omega
            have h1 := hmono.monotone hj_le
            have h2 := strictMono_add_one_le hpos hmono j
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          have := Finset.card_le_card hsub; rw [Finset.card_range] at this; change i < S.card; omega
        · intro hi; by_contra hnot
          have hsub : S ⊆ Finset.range i := fun j hj => Finset.mem_range.mpr (by
            have hj_le := (Finset.mem_filter.mp hj).2
            by_contra hge; push_neg at hge
            have h1 := hmono.monotone hge
            have h2 := strictMono_add_one_le hpos hmono i
            exact hnot ⟨by omega, by omega⟩)
          have := Finset.card_le_card hsub; rw [Finset.card_range] at this; change i < S.card at hi; omega
      let f : ℕ → ℕ := fun i => a i + a (i + 1)
      have hf_inj : Function.Injective f := by
        intro i j hij; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hmono hlt; have h2 := hmono (Nat.add_lt_add_right hlt 1); dsimp [f] at hij; omega
        · have h1 := hmono hgt; have h2 := hmono (Nat.add_lt_add_right hgt 1); dsimp [f] at hij; omega
      have hsub_TN : (Finset.range (S.card - 1)).image f ⊆ TN := by
        intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have hi_lt : i + 1 < S.card := by have := Finset.mem_range.mp hi; omega
        have hi1_in : i + 1 ∈ S := by rw [hS_eq, Finset.mem_range]; exact hi_lt
        have h1 : a (i + 1) ≤ N / 2 := (Finset.mem_filter.mp hi1_in).2
        have h2 : a i < a (i + 1) := hmono (Nat.lt_succ_self i)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; have := hpos i; omega,
          by dsimp [f]; omega⟩, ⟨i, rfl⟩⟩
      have hcard_TN : S.card - 1 ≤ TN.card := by
        calc S.card - 1 = (Finset.range (S.card - 1)).card := (Finset.card_range _).symm
          _ = ((Finset.range (S.card - 1)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ TN.card := Finset.card_le_card hsub_TN
      omega
  by_cases hN20 : N < 20
  · change 120 * (AN.card + AH.card) ≤ 119 * N + 151
    omega
  · let Q := Finset.Icc 1 ((N - 20) / 12)
    have hq_lb : Q.card ≤ ∑ q ∈ Q, (cPairs_c3_257.filter (fun p => p.1 * q + p.2 ∈ D2 a)).card := by
      calc Q.card = ∑ _q ∈ Q, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => by
            obtain ⟨p, hp_mem, hpD⟩ := l6_hit_d2_c3_257 a hpos hmono hsocf q (Finset.mem_Icc.mp hq).1
            exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hpD⟩⟩
    have hswap : ∑ q ∈ Q, (cPairs_c3_257.filter (fun p => p.1 * q + p.2 ∈ D2 a)).card =
        ∑ p ∈ cPairs_c3_257, (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsub_y : ∀ q ∈ Q, ∀ p ∈ cPairs_c3_257, p.1 * q + p.2 ∈ D2 a → p.1 * q + p.2 ∈ DN := by
      intro q hq p hp hD
      have hq_bd := Finset.mem_Icc.mp hq
      have hp_bd := c3_257_bounds p hp
      have h12 : 12 * ((N - 20) / 12) ≤ N - 20 := Nat.mul_div_le (N - 20) 12
      have hle_N : p.1 * q + p.2 ≤ N := by
        calc p.1 * q + p.2 ≤ 12 * ((N - 20) / 12) + 20 :=
              Nat.add_le_add (Nat.mul_le_mul hp_bd.2.1 hq_bd.2) hp_bd.2.2
          _ ≤ N := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle_N⟩, hD⟩
    have hsum_ub : ∑ p ∈ cPairs_c3_257, (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).card ≤ 10 * DN.card := by
      calc _ ≤ ∑ p ∈ cPairs_c3_257, (DN.filter (fun y => y % p.1 = p.2 % p.1)).card := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1_pos : 1 ≤ p.1 := (c3_257_bounds p hp).1
            have hinj : Set.InjOn (fun q : ℕ => p.1 * q + p.2) (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a) : Set ℕ) :=
              fun q1 _ q2 _ heq => Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel heq)
            have himg_sub : (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).image (fun q => p.1 * q + p.2) ⊆
                DN.filter (fun y => y % p.1 = p.2 % p.1) := by
              intro y hy; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hqQ, hqD⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨hsub_y q hqQ p hp hqD, by rw [Nat.mul_add_mod]⟩
            calc _ = ((Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).image (fun q => p.1 * q + p.2)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ _ := Finset.card_le_card himg_sub
        _ = ∑ y ∈ DN, (cPairs_c3_257.filter (fun p => y % p.1 = p.2 % p.1)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ ≤ ∑ _y ∈ DN, 10 := Finset.sum_le_sum fun y _ => by
            have hfilt : cPairs_c3_257.filter (fun p => y % p.1 = p.2 % p.1) =
                cPairs_c3_257.filter (fun p => (y % 24) % p.1 = p.2 % p.1) := by
              ext p; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hp, heq⟩; refine ⟨hp, by rwa [Nat.mod_mod_of_dvd y (c3_257_dvd24 p hp)]⟩
              · rintro ⟨hp, heq⟩; refine ⟨hp, by rwa [Nat.mod_mod_of_dvd y (c3_257_dvd24 p hp)] at heq⟩
            rw [hfilt]
            exact c3_257_mult_le_10 ⟨y % 24, Nat.mod_lt y (by norm_num)⟩
        _ = 10 * DN.card := by simp [Nat.mul_comm]
    have hQ_card : Q.card = (N - 20) / 12 := by simp [Q, Nat.card_Icc]
    have hDN_lb : N ≤ 120 * DN.card + 31 := by
      have : (N - 20) / 12 ≤ 10 * DN.card := by omega
      omega
    change 120 * (AN.card + AH.card) ≤ 119 * N + 151
    omega

end Erdos839PairCap119_120
