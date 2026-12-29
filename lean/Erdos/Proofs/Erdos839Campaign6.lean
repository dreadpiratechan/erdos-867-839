import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839DivRecip

/-!
# Campaign VI — Unconditional Theorems for Erdős #839 (`Erdos839Campaign6`)

Formalizes five unconditional theorems directly against `Erdos839V2.SumOfConsecutiveFree`:
1. `erdos839_limsup_gap_ge_3` — every strictly increasing positive SOCF sequence has
   infinitely many gaps `a (n + 1) - a n ≥ 3` (18-step branch-free unit propagation).
2. `erdos839_pair_sum_cap`, `erdos839_pair_sum_cap_Iic`, `erdos839_density_cap`,
   `erdos839_lowerDensity_le_two_thirds` — finite pair-sum injection,
   `upperDensity + (1 / 2) * lowerDensity ≤ 1`, and `lowerDensity ≤ 2 / 3`.
3. `erdos839_no_eventually_periodic` — no strictly increasing positive SOCF sequence has
   an eventually periodic membership predicate.
4. `erdos839_aSeq_logDensity_zero` — `Erdos839DivRecip.aSeq` has logarithmic density `0`.
5. `erdos839_no_beatty` — no Beatty sequence `a n = ⌊α * (n + 1) + β⌋` (`α ≥ 1`, `β ∈ [0, 1)`)
   is `SumOfConsecutiveFree`.

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

open Filter Set Finset Real

namespace Erdos839Campaign6

/-! ## Helper Lemmas on Consecutive Elements of `Set.range a` -/

private lemma strictMono_add_one_le {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) :
    ∀ n : ℕ, n + 1 ≤ a n
  | 0 => hpos 0
  | n + 1 => by
    have ih := strictMono_add_one_le hpos hmono n
    have hlt : a n < a (n + 1) := hmono (Nat.lt_succ_self n)
    omega

private lemma socf_consec2_not_mem {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) {u v : ℕ}
    (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) (huv : u < v)
    (hconsec : ∀ x, u < x → x < v → x ∉ Set.range a) :
    u + v ∉ Set.range a := by
  obtain ⟨j, rfl⟩ := hu
  obtain ⟨k, rfl⟩ := hv
  have hjk : j < k := hmono.lt_iff_lt.mp huv
  have hk_eq : k = j + 1 := by
    by_contra hne
    have hlt : j + 1 < k := by omega
    exact hconsec (a (j + 1)) (hmono (Nat.lt_succ_self j)) (hmono hlt) ⟨j + 1, rfl⟩
  subst hk_eq
  rintro ⟨i, hi⟩
  have hki : j + 1 < i := by
    have hlt : a (j + 1) < a i := by have := hpos j; omega
    exact hmono.lt_iff_lt.mp hlt
  have hsum : ∑ l ∈ Finset.Icc j (j + 1), a l = a j + a (j + 1) := by
    have : Finset.Icc j (j + 1) = {j, j + 1} := by ext l; simp; omega
    rw [this, Finset.sum_pair (by omega)]
  exact hsocf i j (j + 1) (by omega) hki (hi.trans hsum.symm)

private lemma socf_consec3_not_mem {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) {u v w : ℕ}
    (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) (hw : w ∈ Set.range a)
    (huv : u < v) (hvw : v < w)
    (hconsec : ∀ x, u < x → x < w → x ∈ Set.range a → x = v) :
    u + v + w ∉ Set.range a := by
  obtain ⟨j, rfl⟩ := hu
  obtain ⟨k, rfl⟩ := hv
  obtain ⟨m, rfl⟩ := hw
  have hjk : j < k := hmono.lt_iff_lt.mp huv
  have hkm : k < m := hmono.lt_iff_lt.mp hvw
  have hk_eq : k = j + 1 := by
    by_contra hne
    have h1 : j + 1 < k := by omega
    have heq := hconsec (a (j + 1)) (hmono (Nat.lt_succ_self j))
      (hmono (lt_trans h1 hkm)) ⟨j + 1, rfl⟩
    exact ne_of_lt (hmono h1) heq
  subst hk_eq
  have hm_eq : m = j + 2 := by
    by_contra hne
    have h1 : j + 2 < m := by omega
    have heq := hconsec (a (j + 2)) (hmono (by omega : j < j + 2))
      (hmono h1) ⟨j + 2, rfl⟩
    exact ne_of_gt (hmono (by omega : j + 1 < j + 2)) heq
  subst hm_eq
  rintro ⟨i, hi⟩
  have hmi : j + 2 < i := by
    have hlt : a (j + 2) < a i := by have := hpos j; omega
    exact hmono.lt_iff_lt.mp hlt
  have hsum : ∑ l ∈ Finset.Icc j (j + 2), a l = a j + a (j + 1) + a (j + 2) := by
    have : Finset.Icc j (j + 2) = {j, j + 1, j + 2} := by ext l; simp; omega
    rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  exact hsocf i j (j + 2) (by omega) hmi (hi.trans hsum.symm)

/-! ## Theorem 1: Unconditional `limsup (a (n + 1) - a n) ≥ 3` -/

/-- **Star Theorem:** Every strictly increasing positive `SumOfConsecutiveFree` sequence has
    infinitely many gaps of size at least `3` (18-step branch-free unit propagation). -/
theorem erdos839_limsup_gap_ge_3 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    ∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧ 3 ≤ a (n + 1) - a n := by
  classical
  intro N0
  by_contra hno
  push_neg at hno
  let A : Set ℕ := Set.range a
  let M0 : ℕ := a N0
  have hM0_pos : 1 ≤ M0 := hpos N0
  have hgap : ∀ z : ℕ, M0 ≤ z → z ∈ A ∨ z + 1 ∈ A := by
    intro z hz
    have hex : ∃ n : ℕ, z < a n :=
      ⟨z, lt_of_lt_of_le (Nat.lt_succ_self z) (strictMono_add_one_le hpos hmono z)⟩
    let n := Nat.find hex
    have hn_gt : z < a n := Nat.find_spec hex
    have hN0_lt : N0 < n := hmono.lt_iff_lt.mp (lt_of_le_of_lt hz hn_gt)
    have hn_pred_le : a (n - 1) ≤ z := not_lt.mp (Nat.find_min hex (by omega))
    have hstep : a n - a (n - 1) < 3 := by
      have h := hno (n - 1) (by omega)
      have heq : n - 1 + 1 = n := by omega
      rwa [heq] at h
    by_cases heq : a (n - 1) = z
    · exact Or.inl ⟨n - 1, heq⟩
    · by_cases h1 : a n = z + 1
      · exact Or.inr ⟨n, h1⟩
      · omega
  -- Step 1: Existence of a fork `L ≥ M0 + 1` with `L ∉ A ∧ L + 1 ∈ A ∧ L + 2 ∈ A`.
  have hfork : ∃ L : ℕ, M0 + 1 ≤ L ∧ L ∉ A ∧ L + 1 ∈ A ∧ L + 2 ∈ A := by
    by_cases hall : ∀ m : ℕ, M0 + 1 ≤ m → m ∈ A
    · exfalso
      have hnot := socf_consec2_not_mem hpos hmono hsocf
        (hall (M0 + 1) le_rfl) (hall (M0 + 2) (by omega)) (by omega) (fun x hx1 hx2 => by omega)
      exact hnot (hall (M0 + 1 + (M0 + 2)) (by omega))
    · push_neg at hall
      obtain ⟨m, hm_ge, hm_not⟩ := hall
      by_cases hpair : ∃ r : ℕ, m < r ∧ r ∈ A ∧ r + 1 ∈ A
      · let r0 := Nat.find hpair
        obtain ⟨hr_gt, hr1, hr2⟩ := Nat.find_spec hpair
        refine ⟨r0 - 1, by omega, ?_, ?_, ?_⟩
        · by_cases heq : r0 - 1 = m
          · rwa [heq]
          · intro hmem
            have hmin := Nat.find_min hpair (by omega : r0 - 1 < r0)
            exact hmin ⟨by omega, hmem, by rwa [show r0 - 1 + 1 = r0 by omega]⟩
        · rwa [show r0 - 1 + 1 = r0 by omega]
        · rwa [show r0 - 1 + 2 = r0 + 1 by omega]
      · exfalso
        push_neg at hpair
        have halt : ∀ t : ℕ, m + 2 * t + 1 ∈ A ∧ m + 2 * t + 2 ∉ A := by
          intro t
          induction t with
          | zero =>
            have h1 : m + 1 ∈ A := (hgap m (by omega)).resolve_left hm_not
            have h2 : m + 2 ∉ A := hpair (m + 1) (by omega) h1
            exact ⟨h1, h2⟩
          | succ t ih =>
            have h1 : m + 2 * t + 3 ∈ A := (hgap (m + 2 * t + 2) (by omega)).resolve_left ih.2
            have h2 : m + 2 * t + 4 ∉ A := hpair (m + 2 * t + 3) (by omega) h1
            exact ⟨by rwa [show m + 2 * (t + 1) + 1 = m + 2 * t + 3 by omega],
              by rwa [show m + 2 * (t + 1) + 2 = m + 2 * t + 4 by omega]⟩
        have h1 : m + 1 ∈ A := (halt 0).1
        have h2 : m + 2 ∉ A := (halt 0).2
        have h3 : m + 3 ∈ A := (halt 1).1
        have h4 : m + 4 ∉ A := (halt 1).2
        have h5 : m + 5 ∈ A := (halt 2).1
        have hnot := socf_consec3_not_mem hpos hmono hsocf h1 h3 h5 (by omega) (by omega)
          (fun x hx1 hx2 hxA => by
            by_cases hx2' : x = m + 2
            · subst hx2'; exact (h2 hxA).elim
            · by_cases hx4' : x = m + 4
              · subst hx4'; exact (h4 hxA).elim
              · omega)
        have hmem_sum : (m + 1) + (m + 3) + (m + 5) ∈ A := by
          convert (halt (m + 4)).1 using 1; omega
        exact hnot hmem_sum
  -- Step 2: 18-step branch-free unit propagation contradiction.
  obtain ⟨L, hL, h0, h1, h2⟩ := hfork
  have s01 : L - 1 ∈ A :=
    (hgap (L - 1) (by omega)).resolve_right (by rwa [show L - 1 + 1 = L by omega])
  have s02 : 2 * L ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf s01 h1 (by omega)
      (fun x hx1 hx2 => by rwa [show x = L by omega])
    rwa [show L - 1 + (L + 1) = 2 * L by omega] at this
  have s03 : 3 * L + 2 ∉ A := by
    have := socf_consec3_not_mem hpos hmono hsocf s01 h1 h2 (by omega) (by omega)
      (fun x hx1 hx2 hxA => by
        by_cases hxL : x = L
        · subst hxL; exact (h0 hxA).elim
        · omega)
    rwa [show L - 1 + (L + 1) + (L + 2) = 3 * L + 2 by omega] at this
  have s04 : 2 * L + 3 ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf h1 h2 (by omega)
      (fun x hx1 hx2 => by omega)
    rwa [show L + 1 + (L + 2) = 2 * L + 3 by omega] at this
  have s05a : 2 * L - 1 ∈ A :=
    (hgap (2 * L - 1) (by omega)).resolve_right (by rwa [show 2 * L - 1 + 1 = 2 * L by omega])
  have s05b : 2 * L + 1 ∈ A := (hgap (2 * L) (by omega)).resolve_left s02
  have s06 : 2 * L + 2 ∈ A := (hgap (2 * L + 2) (by omega)).resolve_right s04
  have s07a : 3 * L + 1 ∈ A := (hgap (3 * L + 1) (by omega)).resolve_right s03
  have s07b : 3 * L + 3 ∈ A := (hgap (3 * L + 2) (by omega)).resolve_left s03
  have s08 : 4 * L ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf s05a s05b (by omega)
      (fun x hx1 hx2 => by rwa [show x = 2 * L by omega])
    rwa [show 2 * L - 1 + (2 * L + 1) = 4 * L by omega] at this
  have s09 : 6 * L + 2 ∉ A := by
    have := socf_consec3_not_mem hpos hmono hsocf s05a s05b s06 (by omega) (by omega)
      (fun x hx1 hx2 hxA => by
        by_cases hx2L : x = 2 * L
        · subst hx2L; exact (s02 hxA).elim
        · omega)
    rwa [show 2 * L - 1 + (2 * L + 1) + (2 * L + 2) = 6 * L + 2 by omega] at this
  have s10 : 4 * L + 3 ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf s05b s06 (by omega)
      (fun x hx1 hx2 => by omega)
    rwa [show 2 * L + 1 + (2 * L + 2) = 4 * L + 3 by omega] at this
  have s11 : 6 * L + 4 ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf s07a s07b (by omega)
      (fun x hx1 hx2 => by rwa [show x = 3 * L + 2 by omega])
    rwa [show 3 * L + 1 + (3 * L + 3) = 6 * L + 4 by omega] at this
  have s12 : 4 * L + 1 ∈ A := (hgap (4 * L) (by omega)).resolve_left s08
  have s13a : 4 * L + 2 ∈ A := (hgap (4 * L + 2) (by omega)).resolve_right s10
  have s13b : 4 * L + 4 ∈ A := (hgap (4 * L + 3) (by omega)).resolve_left s10
  have s14 : 6 * L + 3 ∈ A := (hgap (6 * L + 2) (by omega)).resolve_left s09
  have s15 : 6 * L + 5 ∈ A := (hgap (6 * L + 4) (by omega)).resolve_left s11
  have s16 : 12 * L + 7 ∉ A := by
    have := socf_consec3_not_mem hpos hmono hsocf s12 s13a s13b (by omega) (by omega)
      (fun x hx1 hx2 hxA => by
        by_cases hx4 : x = 4 * L + 3
        · subst hx4; exact (s10 hxA).elim
        · omega)
    rwa [show 4 * L + 1 + (4 * L + 2) + (4 * L + 4) = 12 * L + 7 by omega] at this
  have s17 : 12 * L + 8 ∉ A := by
    have := socf_consec2_not_mem hpos hmono hsocf s14 s15 (by omega)
      (fun x hx1 hx2 => by rwa [show x = 6 * L + 4 by omega])
    rwa [show 6 * L + 3 + (6 * L + 5) = 12 * L + 8 by omega] at this
  rcases hgap (12 * L + 7) (by omega) with hbad | hbad
  · exact s16 hbad
  · exact s17 hbad

/-! ## Theorem 2: Global Pair-Sum Cap & Density Bounds (`d̄ + ½ d̲ ≤ 1`, `d̲ ≤ 2/3`) -/

private lemma pair_sum_not_mem {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (i : ℕ) :
    a i + a (i + 1) ∉ Set.range a :=
  socf_consec2_not_mem hpos hmono hsocf ⟨i, rfl⟩ ⟨i + 1, rfl⟩
    (hmono (Nat.lt_succ_self i))
    (fun x hx1 hx2 ⟨m, hm⟩ => by
      subst hm
      have h1 : i < m := hmono.lt_iff_lt.mp hx1
      have h2 : m < i + 1 := hmono.lt_iff_lt.mp hx2
      omega)

private lemma ncard_range_inter_Iio (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (b : ℕ) :
    (Set.range a ∩ Set.Iio b).ncard = ((Finset.range b).filter (fun i => a i < b)).card := by
  have heq : Set.range a ∩ Set.Iio b = (((Finset.range b).filter (fun i => a i < b)).image a : Set ℕ) := by
    ext x; constructor
    · rintro ⟨⟨i, rfl⟩, hlt⟩
      simp only [Set.mem_Iio] at hlt
      have hi : i < b := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans (strictMono_add_one_le hpos hmono i) (le_of_lt hlt))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩, rfl⟩)
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hmono.injective]

/-- **Theorem 2a (Finite `Iio` Pair-Sum Cap):**
    For every strictly increasing positive SOCF sequence `a` and every `b : ℕ`,
    `|A ∩ [0, b)| + |A ∩ [0, ⌊b / 2⌋)| ≤ b`. -/
theorem erdos839_pair_sum_cap (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (b : ℕ) :
    (Set.range a ∩ Set.Iio b).ncard + (Set.range a ∩ Set.Iio (b / 2)).ncard ≤ b := by
  by_cases hb : b = 0
  · subst hb; simp
  let A : Set ℕ := Set.range a
  let hfin : (Set.Iio b).Finite := Set.finite_Iio b
  have hpart : (A ∩ Set.Iio b).ncard + (Set.Iio b \ A).ncard = b := by
    have hdisj : Disjoint (A ∩ Set.Iio b) (Set.Iio b \ A) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
    have hunion : (A ∩ Set.Iio b) ∪ (Set.Iio b \ A) = Set.Iio b := by
      ext x; constructor
      · rintro (h | h)
        · exact h.2
        · exact h.1
      · intro hx; by_cases hA : x ∈ A
        · exact Or.inl ⟨hA, hx⟩
        · exact Or.inr ⟨hx, hA⟩
    rw [← Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_right) (hfin.subset Set.diff_subset),
      hunion, show (Set.Iio b : Set ℕ) = (Finset.range b : Set ℕ) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_range]
  suffices hmiss : (A ∩ Set.Iio (b / 2)).ncard ≤ (Set.Iio b \ A).ncard by
    change (A ∩ Set.Iio b).ncard + (A ∩ Set.Iio (b / 2)).ncard ≤ b
    omega
  let S := (Finset.range (b / 2)).filter (fun i => a i < b / 2)
  have hS_card_eq : (A ∩ Set.Iio (b / 2)).ncard = S.card :=
    ncard_range_inter_Iio a hpos hmono (b / 2)
  rw [hS_card_eq]
  by_cases hS : S.card = 0
  · omega
  · let m := S.card - 1
    have hS_eq : S = Finset.range S.card := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨_, hlt⟩
        have hsub : Finset.range (i + 1) ⊆ S := by
          intro j hj
          have hj_le : j ≤ i := by have := Finset.mem_range.mp hj; omega
          have h1 : a j ≤ a i := hmono.monotone hj_le
          have h2 : j < b / 2 := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (strictMono_add_one_le hpos hmono j) (by omega))
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, lt_of_le_of_lt h1 hlt⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        change i + 1 ≤ S.card at hcard
        change i < S.card
        omega
      · intro hi
        by_contra hnot
        have hle : ∀ j ∈ S, j < i := fun j hj => by
          have hj_lt : a j < b / 2 := (Finset.mem_filter.mp hj).2
          by_contra hge; push_neg at hge
          have h1 : a i ≤ a j := hmono.monotone hge
          have h2 : i < b / 2 := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans (strictMono_add_one_le hpos hmono i) (by omega))
          exact hnot ⟨h2, lt_of_le_of_lt h1 hj_lt⟩
        have hsub : S ⊆ Finset.range i := fun j hj => Finset.mem_range.mpr (hle j hj)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        change S.card ≤ i at hcard
        change i < S.card at hi
        omega
    have hm_lt : a m < b / 2 := by
      have hm_in : m ∈ S := by rw [hS_eq, Finset.mem_range]; omega
      exact (Finset.mem_filter.mp hm_in).2
    let f : ℕ → ℕ := fun i => a i + a (i + 1)
    let T : Finset ℕ := insert 0 ((Finset.range m).image f)
    have hT_sub : (T : Set ℕ) ⊆ Set.Iio b \ A := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨by simp only [Set.mem_Iio]; omega, fun ⟨n, hn⟩ => by have := hpos n; omega⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hi_lt : i < m := Finset.mem_range.mp hi
        have h1 : a (i + 1) ≤ a m := hmono.monotone (by omega)
        have h2 : a i < a (i + 1) := hmono (Nat.lt_succ_self i)
        exact ⟨by simp only [Set.mem_Iio, f]; omega, pair_sum_not_mem hpos hmono hsocf i⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hmono hlt; have h2 := hmono (Nat.add_lt_add_right hlt 1); dsimp [f] at hij; omega
      · have h1 := hmono hgt; have h2 := hmono (Nat.add_lt_add_right hgt 1); dsimp [f] at hij; omega
    have h0_not_mem : 0 ∉ (Finset.range m).image f := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have := hpos i; dsimp [f] at hi; omega
    have hT_card : T.card = S.card := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hf_inj,
        Finset.card_range]
      omega
    calc S.card = T.card := hT_card.symm
      _ = (T : Set ℕ).ncard := (Set.ncard_coe_finset T).symm
      _ ≤ (Set.Iio b \ A).ncard := Set.ncard_le_ncard hT_sub (hfin.subset Set.diff_subset)

/-- **Theorem 2b (Finite `Iic` Pair-Sum Cap):**
    For every `x : ℕ`, `|A ∩ [0, x]| + |A ∩ [0, ⌊x / 2⌋]| ≤ x + 1`. -/
theorem erdos839_pair_sum_cap_Iic (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (x : ℕ) :
    (Set.range a ∩ Set.Iic x).ncard + (Set.range a ∩ Set.Iic (x / 2)).ncard ≤ x + 1 := by
  have h := erdos839_pair_sum_cap a hpos hmono hsocf (x + 1)
  have heq1 : Set.range a ∩ Set.Iic x = Set.range a ∩ Set.Iio (x + 1) := by
    ext y; simp
  have hsub2 : Set.range a ∩ Set.Iic (x / 2) ⊆ Set.range a ∩ Set.Iio ((x + 1) / 2) ∪ {x / 2} := by
    intro y ⟨hyA, hyx⟩
    simp only [Set.mem_Iic] at hyx
    by_cases heq : y = x / 2
    · exact Or.inr heq
    · exact Or.inl ⟨hyA, by simp only [Set.mem_Iio]; omega⟩
  have hle2 : (Set.range a ∩ Set.Iic (x / 2)).ncard ≤ (Set.range a ∩ Set.Iio ((x + 1) / 2)).ncard + 1 := by
    have hfin : (Set.range a ∩ Set.Iio ((x + 1) / 2)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    calc (Set.range a ∩ Set.Iic (x / 2)).ncard
        ≤ (Set.range a ∩ Set.Iio ((x + 1) / 2) ∪ {x / 2}).ncard :=
          Set.ncard_le_ncard hsub2 (hfin.union (Set.finite_singleton _))
      _ ≤ (Set.range a ∩ Set.Iio ((x + 1) / 2)).ncard + ({x / 2} : Set ℕ).ncard :=
          Set.ncard_union_le _ _
      _ = (Set.range a ∩ Set.Iio ((x + 1) / 2)).ncard + 1 := by simp
  rw [heq1]
  -- Check parity: if `x` is odd then `x / 2 < (x + 1) / 2`, so no extra `+ 1` is needed!
  by_cases hodd : x % 2 = 1
  · have hsub_odd : Set.range a ∩ Set.Iic (x / 2) ⊆ Set.range a ∩ Set.Iio ((x + 1) / 2) := by
      intro y ⟨hyA, hyx⟩
      exact ⟨hyA, by simp only [Set.mem_Iio]; simp only [Set.mem_Iic] at hyx; omega⟩
    have := Set.ncard_le_ncard hsub_odd ((Set.finite_Iio _).subset Set.inter_subset_right)
    omega
  · -- `x` is even: `x = 2 * k`, `(x + 1) / 2 = k`, use direct `Iic` argument (exact `x + 1` bound).
    have h2 : (x + 1) / 2 = x / 2 := by omega
    rw [h2] at h
    by_cases hmem : x / 2 ∈ Set.range a
    · -- Wait: `a i = x / 2`, then if `x / 2` is excluded from `Iio (x / 2)`, all `m` sums land in `Iic x \ A`!
      have heq_Iic : Set.range a ∩ Set.Iic (x / 2) = (Set.range a ∩ Set.Iio (x / 2)) ∪ {x / 2} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hyA, hle⟩
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl ⟨hyA, hlt⟩
          · exact Or.inr rfl
        · rintro (⟨hyA, hlt⟩ | rfl)
          · exact ⟨hyA, le_of_lt hlt⟩
          · exact ⟨hmem, le_rfl⟩
      by_cases hzero : x = 0
      · subst hzero
        obtain ⟨n, hn⟩ := hmem
        have := hpos n; omega
      · obtain ⟨m, hm⟩ := hmem
        have hm_pos : 1 ≤ x / 2 := by omega
        -- For every `i < m`, `a i + a (i + 1) ≤ a (m - 1) + a m < 2 * a m = x`!
        let f : ℕ → ℕ := fun i => a i + a (i + 1)
        let T : Finset ℕ := insert 0 ((Finset.range m).image f)
        have hT_sub : (T : Set ℕ) ⊆ Set.Iio (x + 1) \ Set.range a := by
          intro y hy
          rw [Finset.mem_coe, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact ⟨by simp only [Set.mem_Iio]; omega, fun ⟨n, hn⟩ => by have := hpos n; omega⟩
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            have hi_lt : i < m := Finset.mem_range.mp hi
            have h1 : a (i + 1) ≤ a m := hmono.monotone (by omega)
            have h2 : a i < a (i + 1) := hmono (Nat.lt_succ_self i)
            exact ⟨by simp only [Set.mem_Iio, f]; omega, pair_sum_not_mem hpos hmono hsocf i⟩
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hmono hlt; have h2 := hmono (Nat.add_lt_add_right hlt 1); dsimp [f] at hij; omega
          · have h1 := hmono hgt; have h2 := hmono (Nat.add_lt_add_right hgt 1); dsimp [f] at hij; omega
        have h0_not_mem : 0 ∉ (Finset.range m).image f := by
          intro h0m; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0m
          have := hpos i; dsimp [f] at hi; omega
        have hT_card : T.card = m + 1 := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hf_inj,
            Finset.card_range]
        have hcard_Iic : (Set.range a ∩ Set.Iic (x / 2)).ncard = m + 1 := by
          have hsub_eq : Set.range a ∩ Set.Iic (x / 2) = ((Finset.range (m + 1)).image a : Set ℕ) := by
            ext y; constructor
            · rintro ⟨⟨i, rfl⟩, hle⟩
              simp only [Set.mem_Iic] at hle
              have hi : i ≤ m := hmono.le_iff_le.mp (by omega)
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
            · intro hy
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
              have hi_le : i ≤ m := by have := Finset.mem_range.mp hi; omega
              exact ⟨⟨i, rfl⟩, by simp only [Set.mem_Iic]; have := hmono.monotone hi_le; omega⟩
          rw [hsub_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
        have hmiss : (Set.range a ∩ Set.Iic (x / 2)).ncard ≤ (Set.Iio (x + 1) \ Set.range a).ncard := by
          rw [hcard_Iic, ← hT_card, ← Set.ncard_coe_finset T]
          exact Set.ncard_le_ncard hT_sub ((Set.finite_Iio _).subset Set.diff_subset)
        have hpart : (Set.range a ∩ Set.Iio (x + 1)).ncard + (Set.Iio (x + 1) \ Set.range a).ncard = x + 1 := by
          have hfin := Set.finite_Iio (x + 1)
          have hdisj : Disjoint (Set.range a ∩ Set.Iio (x + 1)) (Set.Iio (x + 1) \ Set.range a) :=
            Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
          have hunion : (Set.range a ∩ Set.Iio (x + 1)) ∪ (Set.Iio (x + 1) \ Set.range a) = Set.Iio (x + 1) := by
            ext y; constructor
            · rintro (h1 | h2)
              · exact h1.2
              · exact h2.1
            · intro hy; by_cases hA : y ∈ Set.range a
              · exact Or.inl ⟨hA, hy⟩
              · exact Or.inr ⟨hy, hA⟩
          rw [← Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_right) (hfin.subset Set.diff_subset),
            hunion, show (Set.Iio (x + 1) : Set ℕ) = (Finset.range (x + 1) : Set ℕ) by ext y; simp,
            Set.ncard_coe_finset, Finset.card_range]
        omega
    · have heq2 : Set.range a ∩ Set.Iic (x / 2) = Set.range a ∩ Set.Iio (x / 2) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
        exact ⟨fun ⟨hyA, hle⟩ => ⟨hyA, lt_of_le_of_ne hle (fun heq => hmem (heq ▸ hyA))⟩,
          fun ⟨hyA, hlt⟩ => ⟨hyA, le_of_lt hlt⟩⟩
      rw [heq2]; exact h

private lemma partialDensity_nonneg' (S : Set ℕ) (b : ℕ) :
    0 ≤ Erdos839V2.partialDensity S Set.univ b := by
  unfold Erdos839V2.partialDensity; positivity

private lemma partialDensity_le_one' (S : Set ℕ) (b : ℕ) :
    Erdos839V2.partialDensity S Set.univ b ≤ 1 := by
  unfold Erdos839V2.partialDensity
  have hle : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (Set.univ ∩ Set.Iio b).ncard :=
    Set.ncard_le_ncard (fun _ hx => ⟨Set.mem_univ _, hx.2⟩)
      ((Set.finite_Iio b).subset Set.inter_subset_right)
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- **Theorem 2c (Global Density Cap):**
    Every strictly increasing positive SOCF sequence satisfies
    `upperDensity (Set.range a) + (1 / 2) * liminf partialDensity ≤ 1`. -/
theorem erdos839_density_cap (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    Erdos839V2.upperDensity (Set.range a) +
      (1 / 2 : ℝ) * atTop.liminf (fun b : ℕ => Erdos839V2.partialDensity (Set.range a) Set.univ b) ≤ 1 := by
  let A : Set ℕ := Set.range a
  let d : ℕ → ℝ := fun b => Erdos839V2.partialDensity A Set.univ b
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) d :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (partialDensity_nonneg' A))⟩
  have hbdd_hi : atTop.IsBoundedUnder (· ≤ ·) d :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (partialDensity_le_one' A))⟩
  have hden : ∀ n : ℕ, (Set.Iio n : Set ℕ).ncard = n := fun n => by
    rw [show (Set.Iio n : Set ℕ) = (Finset.range n : Set ℕ) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_range]
  have hstep : ∀ b : ℕ, 2 ≤ b → d b + (1 / 2 : ℝ) * d (b / 2) ≤ 1 + 1 / (2 * (b : ℝ)) := by
    intro b hb
    have hcap := erdos839_pair_sum_cap a hpos hmono hsocf b
    have hcapR : ((A ∩ Set.Iio b).ncard : ℝ) + ((A ∩ Set.Iio (b / 2)).ncard : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast hcap
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hdb : d b = ((A ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
      simp [d, Erdos839V2.partialDensity, hden]
    have hdb2 : d (b / 2) = ((A ∩ Set.Iio (b / 2)).ncard : ℝ) / ((b / 2 : ℕ) : ℝ) := by
      simp [d, Erdos839V2.partialDensity, hden]
    have hb2_pos : (0 : ℝ) < ((b / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b / 2)
    have hb2_le : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
      have : 2 * (b / 2) ≤ b := by omega
      have hR : 2 * ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    have hratio : (1 / 2 : ℝ) - 1 / (2 * (b : ℝ)) ≤ ((b / 2 : ℕ) : ℝ) / (b : ℝ) := by
      have : b ≤ 2 * (b / 2) + 1 := by omega
      have hR : (b : ℝ) ≤ 2 * ((b / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      rw [show (1 / 2 : ℝ) - 1 / (2 * (b : ℝ)) = ((b : ℝ) - 1) / (2 * (b : ℝ)) by field_simp]
      rw [div_le_div_iff₀ (by positivity) hb_pos]
      nlinarith
    have hmul : ((1 / 2 : ℝ) - 1 / (2 * (b : ℝ))) * d (b / 2) ≤ ((A ∩ Set.Iio (b / 2)).ncard : ℝ) / (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right hratio (partialDensity_nonneg' A (b / 2))
      have heq : ((b / 2 : ℕ) : ℝ) / (b : ℝ) * d (b / 2) = ((A ∩ Set.Iio (b / 2)).ncard : ℝ) / (b : ℝ) := by
        rw [hdb2]; field_simp [ne_of_gt hb2_pos, ne_of_gt hb_pos]
      linarith
    have hdiv_le : ((A ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) + ((A ∩ Set.Iio (b / 2)).ncard : ℝ) / (b : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hb_pos]; exact hcapR
    have hd_le1 : d (b / 2) ≤ 1 := partialDensity_le_one' A (b / 2)
    have h12b_nn : 0 ≤ 1 / (2 * (b : ℝ)) := by positivity
    nlinarith
  set d_inf := atTop.liminf d
  suffices h : ∀ ε : ℝ, 0 < ε → Erdos839V2.upperDensity A ≤ 1 - (1 / 2 : ℝ) * d_inf + 2 * ε by
    have : Erdos839V2.upperDensity A ≤ 1 - (1 / 2 : ℝ) * d_inf :=
      le_of_forall_pos_le_add fun δ hδ => by
        have := h (δ / 2) (by linarith); linarith
    linarith
  intro ε hε
  have hev_inf : ∀ᶠ n : ℕ in atTop, d_inf - ε < d n :=
    Filter.eventually_lt_of_lt_liminf (by linarith) hbdd_lo
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev_inf
  obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / (2 * ε))
  have hev_sup : ∀ᶠ b : ℕ in atTop, d b ≤ 1 - (1 / 2 : ℝ) * d_inf + 2 * ε := by
    refine Filter.eventually_atTop.mpr ⟨max 2 (max (2 * N1) N2), fun b hb => ?_⟩
    have hb2 : 2 ≤ b := le_trans (le_max_left _ _) hb
    have hb1 : N1 ≤ b / 2 := by
      have : 2 * N1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
      omega
    have hbN2 : N2 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
    have h1 := hstep b hb2
    have h2 : d_inf - ε ≤ d (b / 2) := le_of_lt (hN1 (b / 2) hb1)
    have h3 : 1 / (2 * (b : ℝ)) ≤ ε := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hlt : 1 / (2 * ε) < (b : ℝ) := lt_of_lt_of_le hN2 (by exact_mod_cast hbN2)
      rw [div_lt_iff₀ (by linarith)] at hlt
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  exact Filter.limsup_le_of_le hbdd_lo.isCoboundedUnder_le hev_sup

/-- **Theorem 2d (Unconditional Lower Density Cap `d̲ ≤ 2 / 3`):** -/
theorem erdos839_lowerDensity_le_two_thirds (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    atTop.liminf (fun b : ℕ => Erdos839V2.partialDensity (Set.range a) Set.univ b) ≤ (2 / 3 : ℝ) := by
  let d : ℕ → ℝ := fun b => Erdos839V2.partialDensity (Set.range a) Set.univ b
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) d :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (partialDensity_nonneg' (Set.range a)))⟩
  have hbdd_hi : atTop.IsBoundedUnder (· ≤ ·) d :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (partialDensity_le_one' (Set.range a)))⟩
  have hle : atTop.liminf d ≤ Erdos839V2.upperDensity (Set.range a) :=
    Filter.liminf_le_limsup hbdd_hi hbdd_lo
  have hcap := erdos839_density_cap a hpos hmono hsocf
  linarith

/-! ## Theorem 3: No Eventually Periodic SOCF Sequence -/

/-- **Theorem 3:** No strictly increasing positive `SumOfConsecutiveFree` sequence has an
    eventually periodic membership indicator. -/
theorem erdos839_no_eventually_periodic (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    ¬ ∃ M Q : ℕ, 0 < Q ∧ ∀ x : ℕ, M ≤ x → (x ∈ Set.range a ↔ x + Q ∈ Set.range a) := by
  rintro ⟨M, Q, hQ, hper⟩
  let A : Set ℕ := Set.range a
  -- Periodicity for arbitrary non-negative multiples of `Q`.
  have hper_mul : ∀ t x : ℕ, M ≤ x → (x ∈ A ↔ x + t * Q ∈ A) := by
    intro t x hx
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * Q = t * Q + Q by ring, ← add_assoc]
      exact ih.trans (hper (x + t * Q) (by omega))
  -- Pick `j` with `M ≤ a j`.
  let j := M
  have haj_ge : M ≤ a j := le_trans (Nat.le_succ j) (strictMono_add_one_le hpos hmono j)
  -- Find `p` such that `a (j + p) = a j + Q`!
  have hmem_Q : a j + Q ∈ A := (hper (a j) haj_ge).mp ⟨j, rfl⟩
  obtain ⟨j1, hj1⟩ := hmem_Q
  have hj_lt : j < j1 := hmono.lt_iff_lt.mp (by omega)
  let p := j1 - j
  have hp_pos : 1 ≤ p := by omega
  have hj1_eq : j + p = j1 := by omega
  -- Prove by induction on `n` that `a (j + p + n) = a (j + n) + Q`!
  have hshift1 : ∀ n : ℕ, a (j + p + n) = a (j + n) + Q := by
    intro n
    induction n with
    | zero => simpa [hj1_eq] using hj1
    | succ n ih =>
      have hge_M : M ≤ a (j + n) := le_trans haj_ge (hmono.monotone (by omega))
      apply le_antisymm
      · -- `a (j + n + 1) + Q ∈ A` and is strictly greater than `a (j + p + n)`.
        have hmem_nxt : a (j + n + 1) + Q ∈ A := (hper (a (j + n + 1)) (by
          exact le_trans hge_M (le_of_lt (hmono (Nat.lt_succ_self _))))).mp ⟨j + n + 1, rfl⟩
        obtain ⟨k, hk⟩ := hmem_nxt
        have hlt_k : j + p + n < k := hmono.lt_iff_lt.mp (by
          rw [show a (j + p + n) = a (j + n) + Q from ih, hk]
          exact Nat.add_lt_add_right (hmono (Nat.lt_succ_self _)) Q)
        have hle_k : j + p + (n + 1) ≤ k := by omega
        calc a (j + p + (n + 1)) ≤ a k := hmono.monotone hle_k
          _ = a (j + (n + 1)) + Q := by rw [hk, show j + (n + 1) = j + n + 1 by omega]
      · -- `a (j + p + (n + 1)) - Q ∈ A` and is strictly greater than `a (j + n)`.
        have hgt_Q : a (j + n) + Q < a (j + p + (n + 1)) := by
          rw [← ih]; exact hmono (by omega)
        let y := a (j + p + (n + 1)) - Q
        have hy_add : y + Q = a (j + p + (n + 1)) := by omega
        have hy_ge_M : M ≤ y := by omega
        have hy_mem : y ∈ A := (hper y hy_ge_M).mpr ⟨j + p + (n + 1), hy_add.symm⟩
        obtain ⟨k, hk⟩ := hy_mem
        have hlt_k : j + n < k := hmono.lt_iff_lt.mp (by omega)
        have hle_k : j + (n + 1) ≤ k := by omega
        have : a (j + (n + 1)) ≤ y := hk ▸ hmono.monotone hle_k
        omega
  -- By induction on `t`: `a (j + t * p + r) = a (j + r) + t * Q`.
  have hshift : ∀ t r : ℕ, a (j + t * p + r) = a (j + r) + t * Q := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih =>
      have heq : j + (t + 1) * p + r = j + p + (t * p + r) := by ring
      rw [heq, hshift1 (t * p + r), show j + (t * p + r) = j + t * p + r by ring, ih]
      ring
  -- Compute `∑ l ∈ Finset.Icc j (j + Q * p), a l ≡ a j (mod Q)`.
  have hsum_split : ∀ m : ℕ,
      ∑ l ∈ Finset.Ico j (j + m * p), a l =
        m * (∑ r ∈ Finset.range p, a (j + r)) + ∑ t ∈ Finset.range m, p * (t * Q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIco : Finset.Ico j (j + (m + 1) * p) =
          Finset.Ico j (j + m * p) ∪ Finset.Ico (j + m * p) (j + m * p + p) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_union]; constructor
        · intro ⟨h1, h2⟩
          by_cases hl : l < j + m * p
          · exact Or.inl ⟨h1, hl⟩
          · exact Or.inr ⟨by omega, by nlinarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, by nlinarith⟩
      have hdj : Disjoint (Finset.Ico j (j + m * p)) (Finset.Ico (j + m * p) (j + m * p + p)) :=
        Finset.disjoint_left.mpr fun l h1 h2 => by
          have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      have hblk : ∑ l ∈ Finset.Ico (j + m * p) (j + m * p + p), a l =
          (∑ r ∈ Finset.range p, a (j + r)) + p * (m * Q) := by
        have hbij : Finset.Ico (j + m * p) (j + m * p + p) = (Finset.range p).image (fun r => j + m * p + r) := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
          · intro ⟨h1, h2⟩; exact ⟨l - (j + m * p), by omega, by omega⟩
          · rintro ⟨r, hr, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun r1 _ r2 _ h => by omega)]
        simp_rw [hshift m]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hIco, Finset.sum_union hdj, ih, hblk, Finset.sum_range_succ]
      ring
  let K : ℕ := (∑ r ∈ Finset.range p, a (j + r)) + (∑ t ∈ Finset.range Q, p * t) + Q
  have hsum_eq : ∑ l ∈ Finset.Icc j (j + Q * p), a l = a j + K * Q := by
    have hIcc : Finset.Icc j (j + Q * p) = insert (j + Q * p) (Finset.Ico j (j + Q * p)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : j + Q * p ∉ Finset.Ico j (j + Q * p) := by simp
    rw [hIcc, Finset.sum_insert hnot, hsum_split Q]
    have hlast : a (j + Q * p) = a j + Q * Q := by simpa using hshift Q 0
    have hfact : ∑ t ∈ Finset.range Q, p * (t * Q) = (∑ t ∈ Finset.range Q, p * t) * Q := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hlast, hfact]
    dsimp only [K]; ring
  have hmem_sum : a j + K * Q ∈ A := (hper_mul K (a j) haj_ge).mp ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := hmem_sum
  have hK_gt : Q < K := by
    have ha0 : a j ≤ ∑ r ∈ Finset.range p, a (j + r) := by
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun r => a (j + r)) (fun _ _ => Nat.zero_le _) h0
      simpa using this
    have := hpos j
    dsimp only [K]; omega
  have hki : j + Q * p < i := by
    have hlast : a (j + Q * p) = a j + Q * Q := by simpa using hshift Q 0
    have hlt : a (j + Q * p) < a i := by rw [hlast, hi]; nlinarith
    exact hmono.lt_iff_lt.mp hlt
  exact hsocf i j (j + Q * p) (by omega) hki (hi.trans hsum_eq.symm)

/-! ## Theorem 4: Logarithmic Density of `Erdos839DivRecip.aSeq` is `0` -/

private lemma block_recip_sum_le_three (k : ℕ) (hk : 2 ≤ k) :
    ∑ x ∈ Erdos839DivRecip.blockSet (Erdos839DivRecip.paramsAt k), (1 : ℝ) / (x : ℝ) ≤ 3 := by
  let p := Erdos839DivRecip.paramsAt k
  have hS : 1 ≤ Erdos839DivRecip.prefixSum (k - 1) := Erdos839DivRecip.prefixSum_pos (by omega)
  have hpr := Erdos839DivRecip.mkParams_props (k := k) (S := Erdos839DivRecip.prefixSum (k - 1)) hk hS
  have h18 : 18 ∣ p.M := hpr.1
  have hy1_def : p.y1 = p.M / 3 + 1 := rfl
  have hy1_lt_y2 : p.y1 < p.y2 := lt_of_le_of_lt (Nat.le_add_right _ _) hpr.2.2.2.2.2.2.2.2.2.2.1
  have hy2_mid := hpr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmid_zl := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzl_lt_zr : p.zL < p.zR :=
    lt_of_le_of_lt hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (lt_of_le_of_lt (Nat.le_add_right _ _) hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hzr_M := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmid_lt := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hy1_pos : (0 : ℝ) < (p.y1 : ℝ) := by exact_mod_cast (by omega : 0 < p.y1)
  have hle_sum : ∑ x ∈ Erdos839DivRecip.blockSet p, (1 : ℝ) / (x : ℝ) ≤
      ((Erdos839DivRecip.blockSet p).card : ℝ) / (p.y1 : ℝ) := by
    calc ∑ x ∈ Erdos839DivRecip.blockSet p, (1 : ℝ) / (x : ℝ)
        ≤ ∑ _x ∈ Erdos839DivRecip.blockSet p, (1 : ℝ) / (p.y1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hbd := Erdos839DivRecip.mem_blockSet_bounds (le_of_lt hy1_lt_y2) hy2_mid hmid_lt
            hmid_zl hzl_lt_zr hzr_M hx
          exact div_le_div_of_nonneg_left (by norm_num) hy1_pos (by exact_mod_cast hbd.1)
      _ = ((Erdos839DivRecip.blockSet p).card : ℝ) / (p.y1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsub_M : Erdos839DivRecip.blockSet p ⊆ Finset.Icc 1 p.M := by
    intro x hx
    have hbd := Erdos839DivRecip.mem_blockSet_bounds (le_of_lt hy1_lt_y2) hy2_mid hmid_lt
      hmid_zl hzl_lt_zr hzr_M hx
    exact Finset.mem_Icc.mpr ⟨by omega, hbd.2⟩
  have hcard_le : (Erdos839DivRecip.blockSet p).card ≤ p.M := by
    have := Finset.card_le_card hsub_M
    simpa [Nat.card_Icc] using this
  have hM_le_3y1 : p.M ≤ 3 * p.y1 := by omega
  have hcard_R : ((Erdos839DivRecip.blockSet p).card : ℝ) ≤ 3 * (p.y1 : ℝ) := by
    exact_mod_cast le_trans hcard_le hM_le_3y1
  calc ∑ x ∈ Erdos839DivRecip.blockSet p, (1 : ℝ) / (x : ℝ)
      ≤ ((Erdos839DivRecip.blockSet p).card : ℝ) / (p.y1 : ℝ) := hle_sum
    _ ≤ 3 := (div_le_iff₀ hy1_pos).mpr hcard_R

private lemma prefix_recip_sum_le (k : ℕ) :
    ∑ x ∈ Erdos839DivRecip.prefixSet k, (1 : ℝ) / (x : ℝ) ≤ 3 * (k : ℝ) := by
  induction k with
  | zero => simp [Erdos839DivRecip.prefixSet, Erdos839DivRecip.stageState]
  | succ k ih =>
    cases k with
    | zero =>
      simp [Erdos839DivRecip.prefixSet, Erdos839DivRecip.stageState]
    | succ k' =>
      rw [Erdos839DivRecip.prefixSet_succ (k' + 1) (by omega)]
      have h1 : ∑ x ∈ Erdos839DivRecip.prefixSet (k' + 1) ∪
          Erdos839DivRecip.blockSet (Erdos839DivRecip.paramsAt (k' + 2)), (1 : ℝ) / (x : ℝ) ≤
          (∑ x ∈ Erdos839DivRecip.prefixSet (k' + 1), (1 : ℝ) / (x : ℝ)) +
          (∑ x ∈ Erdos839DivRecip.blockSet (Erdos839DivRecip.paramsAt (k' + 2)), (1 : ℝ) / (x : ℝ)) := by
        have h := Finset.sum_union_inter
          (s₁ := Erdos839DivRecip.prefixSet (k' + 1))
          (s₂ := Erdos839DivRecip.blockSet (Erdos839DivRecip.paramsAt (k' + 2)))
          (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
        have hnn : 0 ≤ ∑ x ∈ Erdos839DivRecip.prefixSet (k' + 1) ∩
            Erdos839DivRecip.blockSet (Erdos839DivRecip.paramsAt (k' + 2)), (1 : ℝ) / (x : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hb := block_recip_sum_le_three (k' + 2) (by omega)
      push_cast at ih ⊢
      linarith

private lemma params_M_sq_le_50_prefixSum (k : ℕ) (hk : 2 ≤ k) :
    (Erdos839DivRecip.paramsAt k).M ^ 2 ≤ 50 * Erdos839DivRecip.prefixSum k := by
  let p := Erdos839DivRecip.paramsAt k
  let S := Erdos839DivRecip.prefixSum (k - 1)
  have hS : 1 ≤ S := Erdos839DivRecip.prefixSum_pos (by omega)
  have hpr := Erdos839DivRecip.mkParams_props (k := k) (S := S) hk hS
  change 18 ∣ p.M ∧ k * S ≤ p.M ∧ 12 * (S + 10) ≤ p.M ∧
    p.y1 % 3 = 1 ∧ p.y2 % 3 = 2 ∧ p.zL % 3 = 1 ∧ p.zR % 3 = 2 ∧
    p.midLo % 3 = 0 ∧ p.midHi % 3 = 0 ∧ S < p.y1 ∧ p.y1 + S < p.y2 ∧
    p.y2 ≤ p.y1 + S + 3 ∧ p.y2 < p.midLo ∧ p.y1 + p.y2 - 2 ≤ p.zL ∧
    p.zL ≤ p.y1 + p.y2 ∧ p.midHi < p.zL ∧ p.y1 + p.y2 + S < p.zR ∧
    p.zR ≤ p.y1 + p.y2 + S + 3 ∧ p.zR ≤ p.M ∧ p.midLo < p.midHi ∧
    3 * p.y1 = p.M + 3 at hpr
  rcases hpr with ⟨⟨t, ht⟩, _, h12, _, _, _, _, _, _, _, _, hy2_hi, _, _, _, _, _, hzr_hi, _, _, h3y1⟩
  have ht_ge : 8 ≤ t := by omega
  have hzR_le : p.zR ≤ 15 * t := by omega
  let Qhi := Finset.Ico (5 * t + 1) (6 * t)
  let f1 : ℕ → ℕ := fun q => 3 * q + 1
  have hsub : Qhi.image f1 ⊆ Erdos839DivRecip.prefixSet k := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hq_bd := Finset.mem_Ico.mp hq
    have hxB : f1 q ∈ Erdos839DivRecip.blockSet p := by
      simp only [Erdos839DivRecip.blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, f1]
      exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    rw [show k = (k - 1) + 1 by omega, Erdos839DivRecip.prefixSet_succ (k - 1) (by omega)]
    exact Finset.mem_union_right _ (by simpa [p, show (k - 1) + 1 = k by omega] using hxB)
  have hsum_ge : (t - 1) * (15 * t) ≤ Erdos839DivRecip.prefixSum k := by
    rw [Erdos839DivRecip.prefixSum_eq k]
    calc (t - 1) * (15 * t)
        = Qhi.card * (15 * t) := by simp [Qhi]; omega
      _ = ∑ _q ∈ Qhi, (15 * t) := by simp
      _ ≤ ∑ q ∈ Qhi, f1 q := Finset.sum_le_sum fun q hq => by
          have := (Finset.mem_Ico.mp hq).1; dsimp [f1]; omega
      _ = ∑ x ∈ Qhi.image f1, x :=
          (Finset.sum_image (f := id) (fun q1 _ q2 _ h => by change 3 * q1 + 1 = 3 * q2 + 1 at h; omega)).symm
      _ ≤ ∑ x ∈ Erdos839DivRecip.prefixSet k, x := Finset.sum_le_sum_of_subset hsub
  have harith : (18 * t) ^ 2 ≤ 50 * ((t - 1) * (15 * t)) := by
    have h1 : t ≤ 2 * (t - 1) := by omega
    nlinarith
  calc (Erdos839DivRecip.paramsAt k).M ^ 2
      = (18 * t) ^ 2 := by rw [show (Erdos839DivRecip.paramsAt k).M = 18 * t from ht]
    _ ≤ 50 * ((t - 1) * (15 * t)) := harith
    _ ≤ 50 * Erdos839DivRecip.prefixSum k := Nat.mul_le_mul_left 50 hsum_ge

private lemma params_M_double_exp (m : ℕ) :
    2 ^ (2 ^ m) ≤ (Erdos839DivRecip.paramsAt (49 + m)).M := by
  induction m with
  | zero =>
    have hbase : ∀ k : ℕ, 2 ≤ k → 2 ≤ (Erdos839DivRecip.paramsAt k).M := by
      intro k hk
      have hS := Erdos839DivRecip.prefixSum_pos (k := k - 1) (by omega)
      have h12 := (Erdos839DivRecip.prefixSum_le_params_M k hk).2.2.2
      omega
    have hpow : 2 ^ (2 ^ 0) = 2 := by norm_num
    have hadd : 49 + 0 = 49 := by omega
    rw [hpow, hadd]
    exact hbase 49 (by omega)
  | succ m ih =>
    have hsq := params_M_sq_le_50_prefixSum (49 + m) (by omega)
    have hkm := (Erdos839DivRecip.prefixSum_le_params_M (49 + m + 1) (by omega)).2.2.1
    simp only [Nat.add_sub_cancel] at hkm
    have hstep : (Erdos839DivRecip.paramsAt (49 + m)).M ^ 2 ≤
        (Erdos839DivRecip.paramsAt (49 + m + 1)).M := by
      have : 50 * Erdos839DivRecip.prefixSum (49 + m) ≤
          (49 + m + 1) * Erdos839DivRecip.prefixSum (49 + m) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc 2 ^ (2 ^ (m + 1)) = (2 ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (Erdos839DivRecip.paramsAt (49 + m)).M ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ (Erdos839DivRecip.paramsAt (49 + (m + 1))).M := by
          rw [show 49 + (m + 1) = 49 + m + 1 by omega]; exact hstep

/-- **Theorem 4:** The logarithmic density of `Erdos839DivRecip.aSeq` is `0`. -/
theorem erdos839_aSeq_logDensity_zero :
    Filter.Tendsto
      (fun x : ℕ =>
        (∑ n ∈ (Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x),
          (1 : ℝ) / (Erdos839DivRecip.aSeq n : ℝ)) / Real.log (x : ℝ))
      Filter.atTop (nhds 0) := by
  have hy1_mono : ∀ k1 k2 : ℕ, 2 ≤ k1 → k1 ≤ k2 →
      (Erdos839DivRecip.paramsAt k1).y1 ≤ (Erdos839DivRecip.paramsAt k2).y1 := by
    intro k1 k2 hk1 hle
    induction k2, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have hlt := Erdos839DivRecip.params_M_strictMono (k := t) (by omega)
      have : (Erdos839DivRecip.paramsAt t).y1 = (Erdos839DivRecip.paramsAt t).M / 3 + 1 := rfl
      have : (Erdos839DivRecip.paramsAt (t + 1)).y1 = (Erdos839DivRecip.paramsAt (t + 1)).M / 3 + 1 := rfl
      omega
  have hy1_ge_M_prev : ∀ k : ℕ, 3 ≤ k →
      (Erdos839DivRecip.paramsAt (k - 1)).M ≤ (Erdos839DivRecip.paramsAt k).y1 := by
    intro k hk
    have h1 := (Erdos839DivRecip.prefixSum_le_params_M (k - 1) (by omega)).2.1
    have h2 := (Erdos839DivRecip.prefixSum_le_params_M k (by omega)).1
    omega
  -- Show for any `ε > 0`, the ratio is in `[0, ε]` for all sufficiently large `x`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Find `M0 ≥ 1` such that for all `m ≥ M0`, `3 * (50 + m) / (2 ^ m * log 2) < ε`.
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound_seq : ∀ m : ℕ, (3 * (50 + (m : ℝ))) / ((2 ^ m : ℝ) * Real.log 2) ≤
      (153 : ℝ) / ((m + 1 : ℝ) * Real.log 2) := by
    intro m
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hquad : ∀ k : ℕ, (k + 1) * (3 * (50 + k)) ≤ 153 * 2 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k' =>
          have hstep : (k' + 3) * (50 + (k' + 2)) ≤ 2 * ((k' + 2) * (50 + (k' + 1))) := by
            nlinarith
          have h2p : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
          rw [h2p]
          nlinarith
    have h2 : (m + 1 : ℝ) * (3 * (50 + (m : ℝ))) ≤ 153 * (2 ^ m : ℝ) := by
      exact_mod_cast hquad m
    nlinarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (153 / (ε * Real.log 2))
  let X0 := (Erdos839DivRecip.paramsAt (50 + M0)).y1
  refine ⟨max 2 X0, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxX0 : X0 ≤ x := le_trans (le_max_right _ _) hx
  have hx_log_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hratio_nn : 0 ≤ (∑ n ∈ (Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x),
      (1 : ℝ) / (Erdos839DivRecip.aSeq n : ℝ)) / Real.log (x : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (le_of_lt hx_log_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
  -- Pick largest `k` such that `y1_k ≤ x`.
  have h_ex : ∃ r : ℕ, x < (Erdos839DivRecip.paramsAt r).y1 := by
    let r := max 2 (3 * x + 3)
    refine ⟨r, ?_⟩
    have hr : 2 ≤ r := le_max_left _ _
    have hkm := (Erdos839DivRecip.prefixSum_le_params_M r hr).2.2.1
    have hS := Erdos839DivRecip.prefixSum_pos (k := r - 1) (by omega)
    have hM_ge : r ≤ (Erdos839DivRecip.paramsAt r).M :=
      le_trans (by simpa using Nat.mul_le_mul_left r hS) hkm
    have hy1_def : (Erdos839DivRecip.paramsAt r).y1 = (Erdos839DivRecip.paramsAt r).M / 3 + 1 := rfl
    have hrx : 3 * x + 3 ≤ r := le_max_right _ _
    omega
  let k := Nat.find h_ex - 1
  have hy1_01 : ∀ r : ℕ, r ≤ 1 → (Erdos839DivRecip.paramsAt r).y1 ≤ (Erdos839DivRecip.paramsAt 2).y1 := by
    intro r hr
    have hS1 : Erdos839DivRecip.prefixSum 1 = 1 := rfl
    have hM2 : 12 * (1 + 10) ≤ (Erdos839DivRecip.paramsAt 2).M := by
      have := (Erdos839DivRecip.prefixSum_le_params_M 2 le_rfl).2.2.2
      rwa [show 2 - 1 = 1 by omega, hS1] at this
    have hMr : (Erdos839DivRecip.paramsAt r).M = 126 := by
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl <;>
        simp [Erdos839DivRecip.paramsAt, Erdos839DivRecip.mkParams,
          Erdos839DivRecip.prefixSum, Erdos839DivRecip.stageState, Erdos839DivRecip.ceil18]
    change (Erdos839DivRecip.paramsAt r).M / 3 + 1 ≤ (Erdos839DivRecip.paramsAt 2).M / 3 + 1
    omega
  have hk_gt : 50 + M0 ≤ k := by
    by_contra hlt; push_neg at hlt
    have hfind_le : Nat.find h_ex ≤ 50 + M0 := by omega
    have hspec : x < (Erdos839DivRecip.paramsAt (Nat.find h_ex)).y1 := Nat.find_spec h_ex
    by_cases h2f : 2 ≤ Nat.find h_ex
    · have := hy1_mono (Nat.find h_ex) (50 + M0) h2f hfind_le; omega
    · have h1 := hy1_01 (Nat.find h_ex) (by omega)
      have h2 := hy1_mono 2 (50 + M0) le_rfl (by omega)
      omega
  have hx_lt_next : x < (Erdos839DivRecip.paramsAt (k + 1)).y1 := by
    have heq : k + 1 = Nat.find h_ex := by omega
    rw [heq]; exact Nat.find_spec h_ex
  have hy1_le_x : (Erdos839DivRecip.paramsAt k).y1 ≤ x := by
    have hlt_find : k < Nat.find h_ex := by omega
    exact not_lt.mp (Nat.find_min h_ex hlt_find)
  -- Numerator `≤ 3 * k`.
  have hsub_pref' : ((Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x)).image
      Erdos839DivRecip.aSeq ⊆ Erdos839DivRecip.prefixSet k := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have hle : Erdos839DivRecip.aSeq n ≤ x := (Finset.mem_filter.mp hn).2
    have hmemA : Erdos839DivRecip.aSeq n ∈ Erdos839DivRecip.A_set := by
      rw [← Erdos839DivRecip.aSeq_range]; exact ⟨n, rfl⟩
    exact Erdos839DivRecip.mem_prefixSet_of_le (by omega) hmemA (by omega)
  have hnum_le : ∑ n ∈ (Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x),
      (1 : ℝ) / (Erdos839DivRecip.aSeq n : ℝ) ≤ 3 * (k : ℝ) := by
    have hsum_img : ∑ y ∈ ((Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x)).image
        Erdos839DivRecip.aSeq, (1 : ℝ) / (y : ℝ) =
        ∑ n ∈ (Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x),
        (1 : ℝ) / (Erdos839DivRecip.aSeq n : ℝ) :=
      Finset.sum_image (fun i _ j _ h => Erdos839DivRecip.aSeq_strictMono.injective h)
    rw [← hsum_img]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_pref' (fun _ _ _ => by positivity))
      (prefix_recip_sum_le k)
  -- Denominator `≥ 2 ^ m * log 2` where `m = k - 50 ≥ M0`.
  let m := k - 50
  have hk_eq : k = 50 + m := by omega
  have hm_ge : M0 ≤ m := by omega
  have hpow_le_x : 2 ^ (2 ^ m) ≤ x := by
    calc 2 ^ (2 ^ m) ≤ (Erdos839DivRecip.paramsAt (49 + m)).M := params_M_double_exp m
      _ = (Erdos839DivRecip.paramsAt (k - 1)).M := by rw [show k - 1 = 49 + m by omega]
      _ ≤ (Erdos839DivRecip.paramsAt k).y1 := hy1_ge_M_prev k (by omega)
      _ ≤ x := hy1_le_x
  have hlog_ge : (2 ^ m : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h1 : Real.log ((2 ^ (2 ^ m) : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_x)
    have h2 : Real.log ((2 ^ (2 ^ m) : ℕ) : ℝ) = (2 ^ m : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    linarith
  have hnum_eq : (3 : ℝ) * (k : ℝ) = 3 * (50 + (m : ℝ)) := by rw [hk_eq]; push_cast; ring
  calc (∑ n ∈ (Finset.range x).filter (fun n => Erdos839DivRecip.aSeq n ≤ x),
        (1 : ℝ) / (Erdos839DivRecip.aSeq n : ℝ)) / Real.log (x : ℝ)
      ≤ (3 * (50 + (m : ℝ))) / ((2 ^ m : ℝ) * Real.log 2) := by
        rw [← hnum_eq]
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hlog_ge
    _ ≤ (153 : ℝ) / ((m + 1 : ℝ) * Real.log 2) := hbound_seq m
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt : 153 / (ε * Real.log 2) < (m + 1 : ℝ) :=
          lt_of_lt_of_le hM0 (by exact_mod_cast (by omega : M0 ≤ m + 1))
        rw [div_lt_iff₀ (by positivity)] at hlt
        nlinarith

/-! ## Theorem 5 (Bonus): No Beatty Sequence Is `SumOfConsecutiveFree` -/

private lemma exists_nat_fract_mem_Ioo {α β lo hi : ℝ} (hirr : Irrational α)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ lo < Int.fract ((n : ℝ) * α + β) ∧ Int.fract ((n : ℝ) * α + β) < hi := by
  -- Pigeonhole on `fract (n * α)` for `n = 0, ..., N` with `1 / N < hi - lo`.
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / (hi - lo))
  have hN_pos : 0 < N := by
    by_contra h0; push_neg at h0
    have : N = 0 := by omega
    subst this; simp at hN_gt
    have : 0 < 1 / (hi - lo) := div_pos one_pos (by linarith)
    linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < hi - lo := by
    rw [div_lt_iff₀ hNR_pos]
    rw [div_lt_iff₀ (by linarith)] at hN_gt
    linarith
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k.val : ℝ) * α)),
      Nat.floor_lt (mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg _)) |>.mpr (by
        have := Int.fract_lt_one ((k.val : ℝ) * α); nlinarith)⟩
  obtain ⟨k1, k2, hne, hbe⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  have hswap : ∃ d : ℕ, 1 ≤ d ∧
      (Int.fract ((d : ℝ) * α) < 1 / (N : ℝ) ∨ 1 - 1 / (N : ℝ) < Int.fract ((d : ℝ) * α)) := by
    have hnear : ∀ u v : ℕ, u < v →
        Nat.floor ((N : ℝ) * Int.fract ((u : ℝ) * α)) =
        Nat.floor ((N : ℝ) * Int.fract ((v : ℝ) * α)) →
        Int.fract (((v - u : ℕ) : ℝ) * α) < 1 / (N : ℝ) ∨
        1 - 1 / (N : ℝ) < Int.fract (((v - u : ℕ) : ℝ) * α) := by
      intro u v huv hfl
      set fu := Int.fract ((u : ℝ) * α)
      set fv := Int.fract ((v : ℝ) * α)
      have hfu1 := Nat.floor_le (mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg ((u : ℝ) * α)))
      have hfu2 := Nat.lt_floor_add_one ((N : ℝ) * fu)
      have hfv1 := Nat.floor_le (mul_nonneg (le_of_lt hNR_pos) (Int.fract_nonneg ((v : ℝ) * α)))
      have hfv2 := Nat.lt_floor_add_one ((N : ℝ) * fv)
      rw [hfl] at hfu1 hfu2
      have hdiff_lt : |fv - fu| < 1 / (N : ℝ) := by
        rw [abs_lt]
        constructor
        · have hlt1 : fu - fv < 1 / (N : ℝ) := by rw [lt_div_iff₀ hNR_pos]; linarith
          linarith
        · rw [lt_div_iff₀ hNR_pos]; linarith
      have hfr_eq : Int.fract (((v - u : ℕ) : ℝ) * α) = Int.fract (fv - fu) := by
        have hsub : ((v - u : ℕ) : ℝ) * α = (v : ℝ) * α - (u : ℝ) * α := by
          rw [Nat.cast_sub (le_of_lt huv)]; ring
        rw [hsub]
        set zv : ℤ := ⌊(v : ℝ) * α⌋
        set zu : ℤ := ⌊(u : ℝ) * α⌋
        have hv_eq : (v : ℝ) * α = fv + (zv : ℝ) := by
          have := Int.fract_add_floor ((v : ℝ) * α); linarith
        have hu_eq : (u : ℝ) * α = fu + (zu : ℝ) := by
          have := Int.fract_add_floor ((u : ℝ) * α); linarith
        have heq : (v : ℝ) * α - (u : ℝ) * α = (fv - fu) + ((zv - zu : ℤ) : ℝ) := by
          rw [hv_eq, hu_eq]; push_cast; ring
        rw [heq, Int.fract_add_intCast]
      rw [hfr_eq]
      by_cases hle : fu ≤ fv
      · left
        have h0 : 0 ≤ fv - fu := by linarith
        have h1 : fv - fu < 1 := by linarith [Int.fract_lt_one ((v : ℝ) * α), Int.fract_nonneg ((u : ℝ) * α)]
        rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
        exact lt_of_le_of_lt (le_abs_self _) hdiff_lt
      · right
        have h0 : 0 ≤ 1 + (fv - fu) := by linarith [Int.fract_nonneg ((v : ℝ) * α), Int.fract_lt_one ((u : ℝ) * α)]
        have h1 : 1 + (fv - fu) < 1 := by linarith
        have hfeq : Int.fract (fv - fu) = 1 + (fv - fu) := by
          have h1' : Int.fract (fv - fu) = Int.fract ((1 + (fv - fu)) + ((-1 : ℤ) : ℝ)) := by
            congr 1; push_cast; ring
          rw [h1', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]
        rw [hfeq]
        have : -(1 / (N : ℝ)) < fv - fu := (abs_lt.mp hdiff_lt).1
        linarith
    have hfl_eq : Nat.floor ((N : ℝ) * Int.fract ((k1.val : ℝ) * α)) =
        Nat.floor ((N : ℝ) * Int.fract ((k2.val : ℝ) * α)) := congrArg Fin.val hbe
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨k2.val - k1.val, by omega, hnear k1.val k2.val hlt hfl_eq⟩
    · exact ⟨k1.val - k2.val, by omega, hnear k2.val k1.val hgt hfl_eq.symm⟩
  obtain ⟨d, hd_pos, hδ_case⟩ := hswap
  set δ := Int.fract ((d : ℝ) * α)
  have hδ_pos : 0 < δ := by
    have hnn := Int.fract_nonneg ((d : ℝ) * α)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    set zd : ℤ := ⌊(d : ℝ) * α⌋
    have hInt : (d : ℝ) * α = (zd : ℝ) := by
      have hf := Int.fract_add_floor ((d : ℝ) * α)
      linarith
    have hrat : α = (((zd : ℚ) / (d : ℚ) : ℚ) : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      push_cast; field_simp [hdR]; linarith
    exact hirr ⟨(zd : ℚ) / (d : ℚ), hrat.symm⟩
  have hδ_lt1 : δ < 1 := Int.fract_lt_one _
  set f0 := Int.fract (α + β)
  have hf0_nn : 0 ≤ f0 := Int.fract_nonneg _
  have hf0_lt1 : f0 < 1 := Int.fract_lt_one _
  have hstep_fr : ∀ m : ℕ, Int.fract (((1 + m * d : ℕ) : ℝ) * α + β) = Int.fract (f0 + (m : ℝ) * δ) := by
    intro m
    set z0 : ℤ := ⌊α + β⌋
    set zd : ℤ := ⌊(d : ℝ) * α⌋
    have h1 : α + β = f0 + (z0 : ℝ) := by have := Int.fract_add_floor (α + β); linarith
    have h2 : (d : ℝ) * α = δ + (zd : ℝ) := by have := Int.fract_add_floor ((d : ℝ) * α); linarith
    have heq : ((1 + m * d : ℕ) : ℝ) * α + β =
        (f0 + (m : ℝ) * δ) + ((z0 + (m : ℤ) * zd : ℤ) : ℝ) := by
      calc ((1 + m * d : ℕ) : ℝ) * α + β = (α + β) + (m : ℝ) * ((d : ℝ) * α) := by push_cast; ring
        _ = (f0 + (z0 : ℝ)) + (m : ℝ) * (δ + (zd : ℝ)) := by rw [h1, h2]
        _ = (f0 + (m : ℝ) * δ) + ((z0 + (m : ℤ) * zd : ℤ) : ℝ) := by push_cast; ring
    rw [heq, Int.fract_add_intCast]
  rcases hδ_case with hsmall | hlarge
  · have hδ_gap : δ < hi - lo := lt_trans hsmall hinv_lt
    let target := lo + 1 - f0
    have htarget_pos : 0 < target := by linarith
    let m := Nat.floor (target / δ) + 1
    have hm_lo : target < (m : ℝ) * δ := by
      have := Nat.lt_floor_add_one (target / δ)
      have hcast : (m : ℝ) = (Nat.floor (target / δ) : ℝ) + 1 := by push_cast [m]; ring
      rw [hcast]; exact (div_lt_iff₀ hδ_pos).mp this
    have hm_hi : (m : ℝ) * δ ≤ target + δ := by
      have := Nat.floor_le (div_nonneg (le_of_lt htarget_pos) (le_of_lt hδ_pos))
      have hcast : (m : ℝ) = (Nat.floor (target / δ) : ℝ) + 1 := by push_cast [m]; ring
      rw [hcast]
      have : (Nat.floor (target / δ) : ℝ) * δ ≤ target := (le_div_iff₀ hδ_pos).mp this
      linarith
    have hfr : Int.fract (f0 + (m : ℝ) * δ) = f0 + (m : ℝ) * δ - 1 := by
      have h1' : Int.fract (f0 + (m : ℝ) * δ) = Int.fract ((f0 + (m : ℝ) * δ - 1) + ((1 : ℤ) : ℝ)) := by
        congr 1; push_cast; ring
      rw [h1', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    refine ⟨1 + m * d, by omega, ?_, ?_⟩ <;> rw [hstep_fr m, hfr] <;> linarith
  · let eps := 1 - δ
    have heps_pos : 0 < eps := by linarith
    have heps_gap : eps < hi - lo := by linarith
    let target := f0 + 1 - hi
    have htarget_nn : 0 ≤ target := by linarith
    let m := Nat.floor (target / eps) + 1
    have hm_lo : target < (m : ℝ) * eps := by
      have := Nat.lt_floor_add_one (target / eps)
      have hcast : (m : ℝ) = (Nat.floor (target / eps) : ℝ) + 1 := by push_cast [m]; ring
      rw [hcast]; exact (div_lt_iff₀ heps_pos).mp this
    have hm_hi : (m : ℝ) * eps ≤ target + eps := by
      have := Nat.floor_le (div_nonneg htarget_nn (le_of_lt heps_pos))
      have hcast : (m : ℝ) = (Nat.floor (target / eps) : ℝ) + 1 := by push_cast [m]; ring
      rw [hcast]
      have : (Nat.floor (target / eps) : ℝ) * eps ≤ target := (le_div_iff₀ heps_pos).mp this
      linarith
    have hfr_eq : Int.fract (f0 + (m : ℝ) * δ) = f0 + 1 - (m : ℝ) * eps := by
      have heq : f0 + (m : ℝ) * δ = (f0 + 1 - (m : ℝ) * eps) + ((m : ℤ) - 1 : ℤ) := by
        dsimp [eps]; push_cast; ring
      rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    refine ⟨1 + m * d, by omega, ?_, ?_⟩ <;> rw [hstep_fr m, hfr_eq]
    · linarith
    · linarith

/-- **Theorem 5 (Bonus):** No Beatty sequence `a n = ⌊α * (n + 1) + β⌋` with `α ≥ 1` and
    `β ∈ [0, 1)` is `Erdos839V2.SumOfConsecutiveFree`. -/
theorem erdos839_no_beatty (α β : ℝ) (hα : 1 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ¬ Erdos839V2.SumOfConsecutiveFree (fun n => Nat.floor (α * ((n : ℝ) + 1) + β)) := by
  let a : ℕ → ℕ := fun n => Nat.floor (α * ((n : ℝ) + 1) + β)
  intro hsocf
  have hpos : ∀ n, 1 ≤ a n := fun n => Nat.one_le_iff_ne_zero.mpr <| by
    have h1 : (1 : ℝ) ≤ α * ((n : ℝ) + 1) + β := by nlinarith
    exact ne_of_gt (Nat.floor_pos.mpr h1)
  have hmono : StrictMono a := fun i j hij => by
    have hstep : α * ((i : ℝ) + 1) + β + 1 ≤ α * ((j : ℝ) + 1) + β := by
      have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      nlinarith
    have hfl_le : (a i : ℝ) ≤ α * ((i : ℝ) + 1) + β :=
      Nat.floor_le (by nlinarith)
    have hlt : (a i : ℝ) + 1 ≤ α * ((j : ℝ) + 1) + β := by linarith
    have hle : a i + 1 ≤ a j := Nat.le_floor (by push_cast; exact hlt)
    omega
  by_cases hrat : Irrational α
  · -- Irrational case: find `j` so that `a j + a (j + 1) = a (2 * j + 2)`.
    set θ := Int.fract α
    have hθ_pos : 0 < θ := by
      refine lt_of_le_of_ne (Int.fract_nonneg α) fun h0 => ?_
      have hα_int : α = (⌊α⌋ : ℝ) := by have := Int.fract_add_floor α; linarith
      exact hrat ⟨(⌊α⌋ : ℚ), by simpa using hα_int.symm⟩
    have hθ_lt1 : θ < 1 := Int.fract_lt_one α
    let lo := max (0 : ℝ) ((β - θ) / 2)
    let hi := min (1 - θ) ((1 + β - θ) / 2)
    have hlo_nn : 0 ≤ lo := le_max_left _ _
    have hhi_le1 : hi ≤ 1 := le_trans (min_le_left _ _) (by linarith)
    have hlohi : lo < hi := by
      dsimp only [lo, hi]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨n, hn1, hn_lo, hn_hi⟩ := exists_nat_fract_mem_Ioo hrat hlo_nn hlohi hhi_le1 (β := β)
    let j := n - 1
    have hcast_n : ((n : ℝ) * α + β) = α * ((j : ℝ) + 1) + β := by
      have : (n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (show n = j + 1 by omega)
      rw [this]; ring
    rw [hcast_n] at hn_lo hn_hi
    set x := α * ((j : ℝ) + 1) + β
    set u := Int.fract x
    have hu_nn : 0 ≤ u := Int.fract_nonneg x
    have hu_lt_lo : max (0 : ℝ) ((β - θ) / 2) < u := hn_lo
    have hu_lt_hi : u < min (1 - θ) ((1 + β - θ) / 2) := hn_hi
    have hu_θ : u + θ < 1 := by linarith [(lt_min_iff.mp hu_lt_hi).1]
    have h2u_lo : 0 ≤ 2 * u + θ - β := by linarith [(max_lt_iff.mp hu_lt_lo).2]
    have h2u_hi : 2 * u + θ - β < 1 := by linarith [(lt_min_iff.mp hu_lt_hi).2]
    have hx_nn : 0 ≤ x := by nlinarith
    have hα_nn : 0 ≤ α := by linarith
    have hfl_eq_int : ∀ (y : ℝ), 0 ≤ y → (Nat.floor y : ℤ) = ⌊y⌋ := fun y hy =>
      (Int.floor_eq_iff.mpr ⟨by push_cast; exact Nat.floor_le hy, by push_cast; exact Nat.lt_floor_add_one y⟩).symm
    set zx : ℤ := ⌊x⌋
    set zα : ℤ := ⌊α⌋
    have hx_eq : x = u + (zx : ℝ) := by have := Int.fract_add_floor x; linarith
    have hα_eq : α = θ + (zα : ℝ) := by have := Int.fract_add_floor α; linarith
    have haj_eq : (a j : ℤ) = zx := hfl_eq_int x hx_nn
    have ha_j1 : (a (j + 1) : ℤ) = zx + zα := by
      have heq : α * (((j + 1 : ℕ) : ℝ) + 1) + β = (u + θ) + ((zx + zα : ℤ) : ℝ) := by
        calc α * (((j + 1 : ℕ) : ℝ) + 1) + β = x + α := by dsimp [x]; push_cast; ring
          _ = (u + (zx : ℝ)) + (θ + (zα : ℝ)) := by rw [hx_eq, hα_eq]
          _ = (u + θ) + ((zx + zα : ℤ) : ℝ) := by push_cast; ring
      have hnn : 0 ≤ α * (((j + 1 : ℕ) : ℝ) + 1) + β := by nlinarith
      rw [show (a (j + 1) : ℤ) = ⌊α * (((j + 1 : ℕ) : ℝ) + 1) + β⌋ from hfl_eq_int _ hnn]
      rw [heq, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, zero_add]
    have ha_2j2 : (a (2 * j + 2) : ℤ) = 2 * zx + zα := by
      have heq : α * (((2 * j + 2 : ℕ) : ℝ) + 1) + β = (2 * u + θ - β) + ((2 * zx + zα : ℤ) : ℝ) := by
        calc α * (((2 * j + 2 : ℕ) : ℝ) + 1) + β = 2 * x + α - β := by dsimp [x]; push_cast; ring
          _ = 2 * (u + (zx : ℝ)) + (θ + (zα : ℝ)) - β := by rw [hx_eq, hα_eq]
          _ = (2 * u + θ - β) + ((2 * zx + zα : ℤ) : ℝ) := by push_cast; ring
      have hnn : 0 ≤ α * (((2 * j + 2 : ℕ) : ℝ) + 1) + β := by nlinarith
      rw [show (a (2 * j + 2) : ℤ) = ⌊α * (((2 * j + 2 : ℕ) : ℝ) + 1) + β⌋ from hfl_eq_int _ hnn]
      rw [heq, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨h2u_lo, h2u_hi⟩, zero_add]
    have hsum_eq : a (2 * j + 2) = ∑ l ∈ Finset.Icc j (j + 1), a l := by
      have : Finset.Icc j (j + 1) = {j, j + 1} := by ext l; simp; omega
      rw [this, Finset.sum_pair (by omega)]
      zify; linarith
    exact hsocf (2 * j + 2) j (j + 1) (by omega) (by omega) hsum_eq
  · -- Rational case: `α = p / q` is periodic with period `p`.
    rw [Irrational, not_not] at hrat
    obtain ⟨r, hr⟩ := hrat
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast this
    let p : ℕ := r.num.natAbs
    let q : ℕ := r.den
    have hq_pos : 0 < q := r.pos
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hp_pos : 0 < p := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hα_eq : α = (p : ℝ) / (q : ℝ) := by
      rw [← hr, Rat.cast_def]
      congr 1
      have : (r.num : ℝ) = ((r.num.natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_natCast]
        exact congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (le_of_lt hnum_pos)).symm
      exact this
    have hshift : ∀ n : ℕ, a (n + q) = a n + p := by
      intro n
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
      have heq : α * (((n + q : ℕ) : ℝ) + 1) + β = (α * ((n : ℝ) + 1) + β) + (p : ℝ) := by
        rw [hα_eq]; push_cast; field_simp [hqR]; ring
      dsimp only [a]
      rw [heq, Nat.floor_add_natCast (by nlinarith)]
    refine erdos839_no_eventually_periodic a hpos hmono hsocf ⟨a 0, p, hp_pos, ?_⟩
    intro x hx
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n + q, hshift n⟩
    · rintro ⟨m, hm⟩
      have hge : a q ≤ a m := by
        have := hshift 0; simp only [zero_add] at this; omega
      have hqm : q ≤ m := hmono.le_iff_le.mp hge
      refine ⟨m - q, ?_⟩
      have := hshift (m - q)
      rw [show m - q + q = m by omega] at this
      omega

end Erdos839Campaign6
