import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs

/-!
# Exact Level-5 Unrestricted Upper Bound: `u_0 = 1/12 ⇒ |A| ≤ (5/8) * N + 10` (`UpperBoundU12.lean`)

Formalizes Subagent C's 9-line human-readable exact dual certificate `cut_G24_u1/12`
(Campaign V, Objectives 5 & 6):

For **every** `N : ℕ` and **every** consecutive-sum-free set `A ⊆ Finset.Icc (N / 12 + 1) N`
(NO spine, NO periodicity, NO band assumptions — unrestricted Level-5 theorem!):
  `(A.card : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 10`

Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
-/

namespace Erdos867UpperBoundU12

open Finset Erdos867V2

/-- Exact discrete consecutive `j`-sum injection on any interval slice `B = Ioc a b ∩ A`!
    Maps `i ∈ [0, B.card - (j - 1))` to `∑ t < j, e (i + t)` where `e = B.orderEmbOfFin rfl`. -/
private lemma consec_j_card_le {A : Finset ℕ} (hcsf : ConsecutiveSumFree A)
    {a b j lo hi : ℕ} (hj : 2 ≤ j)
    (hlo : lo < j * (a + 1)) (hhi : j * b ≤ hi) :
    (Finset.Ioc a b ∩ A).card ≤ (Finset.Ioc lo hi \ A).card + (j - 1) := by
  classical
  set B := Finset.Ioc a b ∩ A
  by_cases hsmall : B.card < j
  · omega
  let e : Fin B.card ↪o ℕ := B.orderEmbOfFin rfl
  let m := B.card - (j - 1)
  let f : Fin m → ℕ := fun i => ∑ t : Fin j, e ⟨i.1 + t.1, by omega⟩
  have he_mem : ∀ k : Fin B.card, e k ∈ B := fun k => B.orderEmbOfFin_mem rfl k
  have hf_inj : Function.Injective f := by
    have hlt_imp : ∀ i₁ i₂ : Fin m, i₁.1 < i₂.1 → f i₁ < f i₂ := fun i₁ i₂ hlt =>
      Finset.sum_lt_sum_of_nonempty (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
        (fun t _ => e.strictMono (by show i₁.1 + t.1 < i₂.1 + t.1; omega))
    intro i₁ i₂ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₁ i₂ hlt)
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₂ i₁ hgt)
  have hf_mem : ∀ i : Fin m, f i ∈ Finset.Ioc lo hi \ A := by
    intro i
    have hlb : lo < f i := by
      have h1 : ∀ t : Fin j, a + 1 ≤ e ⟨i.1 + t.1, by omega⟩ := fun t => by
        have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + t.1, by omega⟩)).1).1
        omega
      have hsum : j * (a + 1) ≤ f i := by
        calc j * (a + 1) = ∑ _t : Fin j, (a + 1) := by simp
          _ ≤ f i := Finset.sum_le_sum (fun t _ => h1 t)
      omega
    have hub : f i ≤ hi := by
      have h1 : ∀ t : Fin j, e ⟨i.1 + t.1, by omega⟩ ≤ b := fun t =>
        (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + t.1, by omega⟩)).1).2
      have hsum : f i ≤ j * b := by
        calc f i ≤ ∑ _t : Fin j, b := Finset.sum_le_sum (fun t _ => h1 t)
          _ = j * b := by simp
      omega
    have hnotA : f i ∉ A := by
      intro hmemA
      set p := e ⟨i.1, by omega⟩
      set q := e ⟨i.1 + (j - 1), by omega⟩
      have hIcc_eq : Finset.Icc p q ∩ A = Finset.univ.image (fun t : Fin j => e ⟨i.1 + t.1, by omega⟩) := by
        ext x; constructor
        · intro hx
          obtain ⟨hxIcc, hxA⟩ := Finset.mem_inter.mp hx
          have hxp := (Finset.mem_Icc.mp hxIcc).1
          have hxq := (Finset.mem_Icc.mp hxIcc).2
          have hp_lo := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1, by omega⟩)).1).1
          have hq_hi := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + (j - 1), by omega⟩)).1).2
          have hxB : x ∈ B := Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hxA⟩
          have hx_rng : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
          obtain ⟨k, rfl⟩ := hx_rng
          have hk1 : i.1 ≤ k.1 := by
            by_contra hlt; push_neg at hlt
            have := e.strictMono (show k < ⟨i.1, by omega⟩ from hlt); omega
          have hk2 : k.1 ≤ i.1 + (j - 1) := by
            by_contra hgt; push_neg at hgt
            have := e.strictMono (show ⟨i.1 + (j - 1), by omega⟩ < k from hgt); omega
          exact Finset.mem_image.mpr ⟨⟨k.1 - i.1, by omega⟩, Finset.mem_univ _, by
            congr 1; apply Fin.ext; change i.1 + (k.1 - i.1) = k.1; omega⟩
        · intro hx
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          refine Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, (Finset.mem_inter.mp (he_mem _)).2⟩
          · exact e.monotone (by show i.1 ≤ i.1 + t.1; omega)
          · exact e.monotone (by show i.1 + t.1 ≤ i.1 + (j - 1); omega)
      have hcard_blk : 2 ≤ (Finset.Icc p q ∩ A).card := by
        rw [hIcc_eq, Finset.card_image_of_injective _ (fun t₁ t₂ ht => by
          have := e.injective ht; ext; simp only [Fin.mk.injEq] at this; omega)]
        simp; omega
      have hsum_blk : ∑ x ∈ Finset.Icc p q ∩ A, x = f i := by
        rw [hIcc_eq, Finset.sum_image (fun t₁ _ t₂ _ ht => by
          have := e.injective ht; ext; simp only [Fin.mk.injEq] at this; omega)]
      have hnot := hcsf p q hcard_blk
      rw [hsum_blk] at hnot
      exact hnot hmemA
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨hlb, hub⟩, hnotA⟩
  have hcard_le : m ≤ (Finset.Ioc lo hi \ A).card := by
    have hsub : Finset.univ.image f ⊆ Finset.Ioc lo hi \ A := by
      intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hf_mem i
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.Ioc lo hi \ A).card := Finset.card_le_card hsub
  omega

private lemma card_sdiff_split {A : Finset ℕ} {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (Finset.Ioc a c \ A).card = (Finset.Ioc a b \ A).card + (Finset.Ioc b c \ A).card := by
  have hun : Finset.Ioc a c \ A = (Finset.Ioc a b \ A) ∪ (Finset.Ioc b c \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hax, hxc⟩, hna⟩; by_cases hxb : x ≤ b
      · exact Or.inl ⟨⟨hax, hxb⟩, hna⟩
      · exact Or.inr ⟨⟨by omega, hxc⟩, hna⟩
    · rintro (⟨⟨hax, hxb⟩, hna⟩ | ⟨⟨hbx, hxc⟩, hna⟩) <;> exact ⟨⟨by omega, by omega⟩, hna⟩
  have hdj : Disjoint (Finset.Ioc a b \ A) (Finset.Ioc b c \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hx1 hx2; omega
  rw [hun, Finset.card_union_of_disjoint hdj]

private lemma card_inter_split {A : Finset ℕ} {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    (Finset.Ioc a c ∩ A).card = (Finset.Ioc a b ∩ A).card + (Finset.Ioc b c ∩ A).card := by
  have hun : Finset.Ioc a c ∩ A = (Finset.Ioc a b ∩ A) ∪ (Finset.Ioc b c ∩ A) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hax, hxc⟩, hna⟩; by_cases hxb : x ≤ b
      · exact Or.inl ⟨⟨hax, hxb⟩, hna⟩
      · exact Or.inr ⟨⟨by omega, hxc⟩, hna⟩
    · rintro (⟨⟨hax, hxb⟩, hna⟩ | ⟨⟨hbx, hxc⟩, hna⟩) <;> exact ⟨⟨by omega, by omega⟩, hna⟩
  have hdj : Disjoint (Finset.Ioc a b ∩ A) (Finset.Ioc b c ∩ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_Ioc] at hx1 hx2; omega
  rw [hun, Finset.card_union_of_disjoint hdj]

/-- **Theorem (Exact Level-5 Unrestricted Upper Bound, `u_0 = 1/12`):**
    For EVERY `N : ℕ` and EVERY consecutive-sum-free set `A ⊆ Finset.Icc (N / 12 + 1) N`
    (zero spine, zero periodicity, zero band assumptions!):
      `(A.card : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 10`. -/
theorem erdos867_u12_le_5_8 {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc (N / 12 + 1) N) (hcsf : ConsecutiveSumFree A) :
    (A.card : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 10 := by
  let p : ℕ → ℕ := fun c => c * N / 24
  have hp_mono : ∀ {c₁ c₂}, c₁ ≤ c₂ → p c₁ ≤ p c₂ := fun h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right N h)
  have h2_eq : p 2 = N / 12 := by simp only [p]; omega
  have h12_eq : p 12 = N / 2 := by simp only [p]; omega
  have h24_eq : p 24 = N := by simp only [p]; omega
  have hp_hi : ∀ j c, j * p c ≤ p (j * c) := fun j c => by
    simp only [p]
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr ?_
    have hq := Nat.div_mul_le_self (c * N) 24
    calc j * (c * N / 24) * 24 = j * ((c * N / 24) * 24) := by ring
      _ ≤ j * (c * N) := Nat.mul_le_mul_left j hq
      _ = (j * c) * N := by ring
  have hp_lo : ∀ j c, 0 < j → p (j * c) < j * (p c + 1) := fun j c hj_pos => by
    simp only [p]
    have hd := Nat.div_add_mod (c * N) 24
    have hm := Nat.mod_lt (c * N) (by decide : 0 < 24)
    have hlt : c * N < (c * N / 24 + 1) * 24 := by omega
    have hmul : (j * c) * N < (j * (c * N / 24 + 1)) * 24 := by
      calc (j * c) * N = j * (c * N) := by ring
        _ < j * ((c * N / 24 + 1) * 24) := Nat.mul_lt_mul_of_pos_left hlt hj_pos
        _ = (j * (c * N / 24 + 1)) * 24 := by ring
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr hmul
  -- 9 exact discrete inequalities matching `cut_G24_u1/12`!
  have i1 : (Finset.Ioc (p 2) (p 3) ∩ A).card ≤ (Finset.Ioc (p 4) (p 6) \ A).card + 1 :=
    consec_j_card_le hcsf (by omega) (hp_lo 2 2 (by omega)) (hp_hi 2 3)
  have i2 : (Finset.Ioc (p 3) (p 4) ∩ A).card ≤ (Finset.Ioc (p 6) (p 8) \ A).card + 1 :=
    consec_j_card_le hcsf (by omega) (hp_lo 2 3 (by omega)) (hp_hi 2 4)
  have i3 : (Finset.Ioc (p 6) (p 7) ∩ A).card ≤ (Finset.Ioc (p 12) (p 14) \ A).card + 1 :=
    consec_j_card_le hcsf (by omega) (hp_lo 2 6 (by omega)) (hp_hi 2 7)
  have i4 : (Finset.Ioc (p 7) (p 8) ∩ A).card ≤ (Finset.Ioc (p 14) (p 16) \ A).card + 1 :=
    consec_j_card_le hcsf (by omega) (hp_lo 2 7 (by omega)) (hp_hi 2 8)
  have i5 : (Finset.Ioc (p 3) (p 4) ∩ A).card ≤ (Finset.Ioc (p 12) (p 16) \ A).card + 3 :=
    consec_j_card_le hcsf (by omega) (hp_lo 4 3 (by omega)) (hp_hi 4 4)
  have i6 : (Finset.Ioc (p 8) (p 12) ∩ A).card ≤ (Finset.Ioc (p 16) (p 24) \ A).card + 1 :=
    consec_j_card_le hcsf (by omega) (hp_lo 2 8 (by omega)) (hp_hi 2 12)
  -- Wait: i6 is 4 separate cells (8..9, 9..10, 10..11, 11..12), OR ONE SINGLE `Ioc (p 8) (p 12)` -> EVEN TIGHTER (`+1` instead of `+4`)!
  -- Convert `sdiff` on `Ioc (p 4) (p 6)` and `Ioc (p 6) (p 8)` via `card_inter_add_card_sdiff`:
  have h46 : (Finset.Ioc (p 4) (p 6) ∩ A).card + (Finset.Ioc (p 4) (p 6) \ A).card = p 6 - p 4 := by
    rw [Finset.card_inter_add_card_sdiff, Nat.card_Ioc]
  have h68 : (Finset.Ioc (p 6) (p 8) ∩ A).card + (Finset.Ioc (p 6) (p 8) \ A).card = p 8 - p 6 := by
    rw [Finset.card_inter_add_card_sdiff, Nat.card_Ioc]
  have h12_24 : (Finset.Ioc (p 12) (p 24) ∩ A).card + (Finset.Ioc (p 12) (p 24) \ A).card = p 24 - p 12 := by
    rw [Finset.card_inter_add_card_sdiff, Nat.card_Ioc]
  -- Exact interval splits!
  have hs_12_16 : (Finset.Ioc (p 12) (p 16) \ A).card =
      (Finset.Ioc (p 12) (p 14) \ A).card + (Finset.Ioc (p 14) (p 16) \ A).card :=
    card_sdiff_split (hp_mono (by omega)) (hp_mono (by omega))
  have hs_12_24 : (Finset.Ioc (p 12) (p 24) \ A).card =
      (Finset.Ioc (p 12) (p 16) \ A).card + (Finset.Ioc (p 16) (p 24) \ A).card :=
    card_sdiff_split (hp_mono (by omega)) (hp_mono (by omega))
  have hi_6_8 : (Finset.Ioc (p 6) (p 8) ∩ A).card =
      (Finset.Ioc (p 6) (p 7) ∩ A).card + (Finset.Ioc (p 7) (p 8) ∩ A).card :=
    card_inter_split (hp_mono (by omega)) (hp_mono (by omega))
  have hi_2_12 : (Finset.Ioc (p 2) (p 12) ∩ A).card =
      (Finset.Ioc (p 2) (p 3) ∩ A).card + (Finset.Ioc (p 3) (p 4) ∩ A).card +
      (Finset.Ioc (p 4) (p 6) ∩ A).card + (Finset.Ioc (p 6) (p 8) ∩ A).card +
      (Finset.Ioc (p 8) (p 12) ∩ A).card := by
    rw [card_inter_split (hp_mono (by omega : 2 ≤ 8)) (hp_mono (by omega : 8 ≤ 12)),
        card_inter_split (hp_mono (by omega : 2 ≤ 6)) (hp_mono (by omega : 6 ≤ 8)),
        card_inter_split (hp_mono (by omega : 2 ≤ 4)) (hp_mono (by omega : 4 ≤ 6)),
        card_inter_split (hp_mono (by omega : 2 ≤ 3)) (hp_mono (by omega : 3 ≤ 4))]
  -- Express `A.card = |Ioc (p 2) (p 12) ∩ A| + |Ioc (p 12) (p 24) ∩ A|`.
  have hA_eq : A.card = (Finset.Ioc (p 2) (p 24) ∩ A).card := by
    have : A = Finset.Ioc (p 2) (p 24) ∩ A := by
      ext x; constructor
      · intro hx; have := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hx⟩
      · intro hx; exact (Finset.mem_inter.mp hx).2
    rw [← this]
  have hA_split : A.card = (Finset.Ioc (p 2) (p 12) ∩ A).card + (Finset.Ioc (p 12) (p 24) ∩ A).card := by
    rw [hA_eq, card_inter_split (hp_mono (by omega : 2 ≤ 12)) (hp_mono (by omega : 12 ≤ 24))]
  -- Exact bound `2 * A.card ≤ 2*(p 24 - p 12) + 2*(p 6 - p 4) + (p 8 - p 6) + 10`!
  have hnat : 2 * A.card ≤ 2 * (p 24 - p 12) + 2 * (p 6 - p 4) + (p 8 - p 6) + 10 := by
    omega
  have hnatR : (2 : ℝ) * (A.card : ℝ) ≤
      2 * ((p 24 - p 12 : ℕ) : ℝ) + 2 * ((p 6 - p 4 : ℕ) : ℝ) + ((p 8 - p 6 : ℕ) : ℝ) + 10 := by
    exact_mod_cast hnat
  have hp_sub1 : ((p 24 - p 12 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 := by
    have : p 24 - p 12 ≤ N / 2 + 1 := by simp only [p]; omega
    have hR : ((p 24 - p 12 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    have hd : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      have : ((N / 2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
      linarith
    linarith
  have hp_sub2 : ((p 6 - p 4 : ℕ) : ℝ) ≤ (N : ℝ) / 12 + 1 := by
    have : 24 * (p 6 - p 4) ≤ 2 * N + 23 := by simp only [p]; omega
    have hR : (24 : ℝ) * ((p 6 - p 4 : ℕ) : ℝ) ≤ 2 * N + 23 := by exact_mod_cast this
    linarith
  have hp_sub3 : ((p 8 - p 6 : ℕ) : ℝ) ≤ (N : ℝ) / 12 + 1 := by
    have : 24 * (p 8 - p 6) ≤ 2 * N + 23 := by simp only [p]; omega
    have hR : (24 : ℝ) * ((p 8 - p 6 : ℕ) : ℝ) ≤ 2 * N + 23 := by exact_mod_cast this
    linarith
  linarith

end Erdos867UpperBoundU12
