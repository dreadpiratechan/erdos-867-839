import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs

/-!
# Exact `L5` Upper Bound for `u₀ = 1 / 9`: `|A| ≤ (11 / 18) * N + 13`

Direct elementary formalization of the Campaign VI Lane 4 E2 certificate `u19_M6j4_G36`
(`nnz = (0, 10, 0)`, exact dual `11 / 18 = 2 / 3 - 1 / 18`):
- `T_2` on `(N / 9, N / 6]` lands in `(2 * (N / 9), 2 * (N / 6)] \ A`.
- `T_3` on `(N / 6, 2 * N / 9]` lands in `(3 * (N / 6), 3 * (2 * N / 9)] \ A`.
- `T_2` on `(N / 3, N / 2]` lands in `(2 * (N / 3), 2 * (N / 2)] \ A`.
Summing gives `(1/9 + 1/6 + 1/3) N + O(1) = (11 / 18) N + O(1)`.

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

open Finset

namespace UpperBoundU19

private lemma consec_sum2_bound {A : Finset ℕ} (hcsf : Erdos867V2.ConsecutiveSumFree A)
    (lo hi : ℕ) :
    (A ∩ Ioc lo hi).card + (A ∩ Ioc (2 * lo) (2 * hi)).card ≤ 2 * (hi - lo) + 1 := by
  let B := A ∩ Ioc lo hi
  let J := Ioc (2 * lo) (2 * hi)
  have hpart : (A ∩ J).card + (J \ A).card = J.card := by
    have hdisj : Disjoint (A ∩ J) (J \ A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (A ∩ J) ∪ (J \ A) = J := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [← card_union_of_disjoint hdisj, hu]
  have hJ_card : J.card = 2 * (hi - lo) := by simp [J, Nat.card_Ioc]; omega
  by_cases hB : B.card ≤ 1
  · change B.card + (A ∩ J).card ≤ 2 * (hi - lo) + 1; omega
  · let e := B.orderEmbOfFin rfl
    let f : ℕ → ℕ := fun i =>
      if h : i + 1 < B.card then e ⟨i, by omega⟩ + e ⟨i + 1, h⟩ else 0
    have hf_sub : (Finset.range (B.card - 1)).image f ⊆ J \ A := by
      intro y hy
      obtain ⟨i, hi_r, rfl⟩ := mem_image.mp hy
      have hi_lt : i + 1 < B.card := by have := mem_range.mp hi_r; omega
      have hf_eq : f i = e ⟨i, by omega⟩ + e ⟨i + 1, hi_lt⟩ := dif_pos hi_lt
      rw [hf_eq]
      set u := e ⟨i, by omega⟩
      set v := e ⟨i + 1, hi_lt⟩
      have huB : u ∈ B := B.orderEmbOfFin_mem rfl ⟨i, by omega⟩
      have hvB : v ∈ B := B.orderEmbOfFin_mem rfl ⟨i + 1, hi_lt⟩
      have huA : u ∈ A := (mem_inter.mp huB).1
      have hvA : v ∈ A := (mem_inter.mp hvB).1
      have huI := mem_Ioc.mp (mem_inter.mp huB).2
      have hvI := mem_Ioc.mp (mem_inter.mp hvB).2
      have huv : u < v := e.strictMono (by show i < i + 1; omega)
      have hIcc_eq : Icc u v ∩ A = {u, v} := by
        ext x; constructor
        · intro hx
          have hxI := mem_Icc.mp (mem_inter.mp hx).1
          have hxA := (mem_inter.mp hx).2
          have hxB : x ∈ (B : Set ℕ) := mem_inter.mpr ⟨hxA, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
          obtain ⟨⟨k, hk⟩, hke⟩ := (B.range_orderEmbOfFin rfl).symm ▸ hxB
          have h1 : i ≤ k := e.strictMono.le_iff_le.mp (hke.symm ▸ hxI.1)
          have h2 : k ≤ i + 1 := e.strictMono.le_iff_le.mp (hke.symm ▸ hxI.2)
          have hk_or : k = i ∨ k = i + 1 := by omega
          rcases hk_or with rfl | rfl
          · simp [← hke, u, e]
          · simp [← hke, v, e]
        · intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_of_lt huv⟩, huA⟩
          · exact mem_inter.mpr ⟨mem_Icc.mpr ⟨le_of_lt huv, le_rfl⟩, hvA⟩
      have hcard2 : 2 ≤ (Icc u v ∩ A).card := by
        rw [hIcc_eq, card_pair (ne_of_lt huv)]
      have hnot : u + v ∉ A := by
        have := hcsf u v hcard2
        rwa [hIcc_eq, sum_pair (ne_of_lt huv)] at this
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hnot⟩
    have hf_inj : Set.InjOn f (Finset.range (B.card - 1) : Set ℕ) := by
      intro i hi j hj hij
      have hi_lt : i + 1 < B.card := by have := mem_range.mp (mem_coe.mp hi); omega
      have hj_lt : j + 1 < B.card := by have := mem_range.mp (mem_coe.mp hj); omega
      have hfi : f i = e ⟨i, by omega⟩ + e ⟨i + 1, hi_lt⟩ := dif_pos hi_lt
      have hfj : f j = e ⟨j, by omega⟩ + e ⟨j + 1, hj_lt⟩ := dif_pos hj_lt
      rw [hfi, hfj] at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : e ⟨i, by omega⟩ < e ⟨j, by omega⟩ := e.strictMono hlt
        have h2 : e ⟨i + 1, hi_lt⟩ < e ⟨j + 1, hj_lt⟩ := e.strictMono (by show i + 1 < j + 1; omega)
        omega
      · have h1 : e ⟨j, by omega⟩ < e ⟨i, by omega⟩ := e.strictMono hgt
        have h2 : e ⟨j + 1, hj_lt⟩ < e ⟨i + 1, hi_lt⟩ := e.strictMono (by show j + 1 < i + 1; omega)
        omega
    have hmiss : B.card - 1 ≤ (J \ A).card := by
      calc B.card - 1 = (Finset.range (B.card - 1)).card := (card_range _).symm
        _ = ((Finset.range (B.card - 1)).image f).card := (card_image_of_injOn hf_inj).symm
        _ ≤ (J \ A).card := card_le_card hf_sub
    change B.card + (A ∩ J).card ≤ 2 * (hi - lo) + 1
    omega

private lemma consec_sum3_bound {A : Finset ℕ} (hcsf : Erdos867V2.ConsecutiveSumFree A)
    (lo hi : ℕ) :
    (A ∩ Ioc lo hi).card + (A ∩ Ioc (3 * lo) (3 * hi)).card ≤ 3 * (hi - lo) + 2 := by
  let B := A ∩ Ioc lo hi
  let J := Ioc (3 * lo) (3 * hi)
  have hpart : (A ∩ J).card + (J \ A).card = J.card := by
    have hdisj : Disjoint (A ∩ J) (J \ A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (A ∩ J) ∪ (J \ A) = J := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [← card_union_of_disjoint hdisj, hu]
  have hJ_card : J.card = 3 * (hi - lo) := by simp [J, Nat.card_Ioc]; omega
  by_cases hB : B.card ≤ 2
  · change B.card + (A ∩ J).card ≤ 3 * (hi - lo) + 2; omega
  · let e := B.orderEmbOfFin rfl
    let f : ℕ → ℕ := fun i =>
      if h : i + 2 < B.card then e ⟨i, by omega⟩ + e ⟨i + 1, by omega⟩ + e ⟨i + 2, h⟩ else 0
    have hf_sub : (Finset.range (B.card - 2)).image f ⊆ J \ A := by
      intro y hy
      obtain ⟨i, hi_r, rfl⟩ := mem_image.mp hy
      have hi_lt : i + 2 < B.card := by have := mem_range.mp hi_r; omega
      have hf_eq : f i = e ⟨i, by omega⟩ + e ⟨i + 1, by omega⟩ + e ⟨i + 2, hi_lt⟩ := dif_pos hi_lt
      rw [hf_eq]
      set u := e ⟨i, by omega⟩
      set v := e ⟨i + 1, by omega⟩
      set w := e ⟨i + 2, hi_lt⟩
      have huB : u ∈ B := B.orderEmbOfFin_mem rfl ⟨i, by omega⟩
      have hvB : v ∈ B := B.orderEmbOfFin_mem rfl ⟨i + 1, by omega⟩
      have hwB : w ∈ B := B.orderEmbOfFin_mem rfl ⟨i + 2, hi_lt⟩
      have huA : u ∈ A := (mem_inter.mp huB).1
      have hvA : v ∈ A := (mem_inter.mp hvB).1
      have hwA : w ∈ A := (mem_inter.mp hwB).1
      have huI := mem_Ioc.mp (mem_inter.mp huB).2
      have hvI := mem_Ioc.mp (mem_inter.mp hvB).2
      have hwI := mem_Ioc.mp (mem_inter.mp hwB).2
      have huv : u < v := e.strictMono (by show i < i + 1; omega)
      have hvw : v < w := e.strictMono (by show i + 1 < i + 2; omega)
      have hIcc_eq : Icc u w ∩ A = {u, v, w} := by
        ext x; constructor
        · intro hx
          have hxI := mem_Icc.mp (mem_inter.mp hx).1
          have hxA := (mem_inter.mp hx).2
          have hxB : x ∈ (B : Set ℕ) := mem_inter.mpr ⟨hxA, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
          obtain ⟨⟨k, hk⟩, hke⟩ := (B.range_orderEmbOfFin rfl).symm ▸ hxB
          have h1 : i ≤ k := e.strictMono.le_iff_le.mp (hke.symm ▸ hxI.1)
          have h2 : k ≤ i + 2 := e.strictMono.le_iff_le.mp (hke.symm ▸ hxI.2)
          have hk_or : k = i ∨ k = i + 1 ∨ k = i + 2 := by omega
          rcases hk_or with rfl | rfl | rfl
          · simp [← hke, u, e]
          · simp [← hke, v, e]
          · simp [← hke, w, e]
        · intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_of_lt (lt_trans huv hvw)⟩, huA⟩
          · exact mem_inter.mpr ⟨mem_Icc.mpr ⟨le_of_lt huv, le_of_lt hvw⟩, hvA⟩
          · exact mem_inter.mpr ⟨mem_Icc.mpr ⟨le_of_lt (lt_trans huv hvw), le_rfl⟩, hwA⟩
      have hcard3 : 2 ≤ (Icc u w ∩ A).card := by
        rw [hIcc_eq, card_insert_of_notMem (by simp; omega), card_pair (ne_of_lt hvw)]
        omega
      have hnot : u + v + w ∉ A := by
        have := hcsf u w hcard3
        rw [hIcc_eq, sum_insert (by simp; omega), sum_pair (ne_of_lt hvw)] at this
        intro hmem; apply this; convert hmem using 1; ring
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hnot⟩
    have hf_inj : Set.InjOn f (Finset.range (B.card - 2) : Set ℕ) := by
      intro i hi j hj hij
      have hi_lt : i + 2 < B.card := by have := mem_range.mp (mem_coe.mp hi); omega
      have hj_lt : j + 2 < B.card := by have := mem_range.mp (mem_coe.mp hj); omega
      have hfi : f i = e ⟨i, by omega⟩ + e ⟨i + 1, by omega⟩ + e ⟨i + 2, hi_lt⟩ := dif_pos hi_lt
      have hfj : f j = e ⟨j, by omega⟩ + e ⟨j + 1, by omega⟩ + e ⟨j + 2, hj_lt⟩ := dif_pos hj_lt
      rw [hfi, hfj] at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : e ⟨i, by omega⟩ < e ⟨j, by omega⟩ := e.strictMono hlt
        have h2 : e ⟨i + 1, by omega⟩ < e ⟨j + 1, by omega⟩ := e.strictMono (by show i + 1 < j + 1; omega)
        have h3 : e ⟨i + 2, hi_lt⟩ < e ⟨j + 2, hj_lt⟩ := e.strictMono (by show i + 2 < j + 2; omega)
        omega
      · have h1 : e ⟨j, by omega⟩ < e ⟨i, by omega⟩ := e.strictMono hgt
        have h2 : e ⟨j + 1, by omega⟩ < e ⟨i + 1, by omega⟩ := e.strictMono (by show j + 1 < i + 1; omega)
        have h3 : e ⟨j + 2, hj_lt⟩ < e ⟨i + 2, hi_lt⟩ := e.strictMono (by show j + 2 < i + 2; omega)
        omega
    have hmiss : B.card - 2 ≤ (J \ A).card := by
      calc B.card - 2 = (Finset.range (B.card - 2)).card := (card_range _).symm
        _ = ((Finset.range (B.card - 2)).image f).card := (card_image_of_injOn hf_inj).symm
        _ ≤ (J \ A).card := card_le_card hf_sub
    change B.card + (A ∩ J).card ≤ 3 * (hi - lo) + 2
    omega

/-- **Exact `L5` Upper Bound for `u₀ = 1 / 9` (Natural Form):**
    `18 * A.card ≤ 11 * N + 234` for every CSF `A ⊆ Finset.Icc (N / 9 + 1) N`. -/
theorem upper_bound_u19_nat (N : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc (N / 9 + 1) N) (hcsf : Erdos867V2.ConsecutiveSumFree A) :
    18 * A.card ≤ 11 * N + 234 := by
  let I1 := Ioc (N / 9) (N / 6)
  let J1 := Ioc (2 * (N / 9)) (2 * (N / 6))
  let I2 := Ioc (N / 6) (2 * N / 9)
  let J2 := Ioc (3 * (N / 6)) (3 * (2 * N / 9))
  let I3 := Ioc (N / 3) (N / 2)
  let J3 := Ioc (2 * (N / 3)) (2 * (N / 2))
  let G : Finset ℕ := {2 * N / 9, N / 3, 2 * (N / 3) - 1, 2 * (N / 3), N}
  have h1 := consec_sum2_bound hcsf (N / 9) (N / 6)
  have h2 := consec_sum3_bound hcsf (N / 6) (2 * N / 9)
  have h3 := consec_sum2_bound hcsf (N / 3) (N / 2)
  have hcov : A ⊆ (A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2) ∪ (A ∩ I3) ∪ (A ∩ J3) ∪ G := by
    intro x hx
    have hxI := mem_Icc.mp (hsub hx)
    simp only [mem_union, mem_inter, I1, J1, I2, J2, I3, J3, G, mem_Ioc, mem_insert, mem_singleton]
    by_cases c1 : x ≤ N / 6
    · left; left; left; left; left; left; exact ⟨hx, by omega, c1⟩
    · by_cases c2 : x ≤ 2 * N / 9
      · left; left; left; left; right; exact ⟨hx, by omega, c2⟩
      · by_cases c3 : x ≤ 2 * (N / 6)
        · left; left; left; left; left; right; exact ⟨hx, by omega, c3⟩
        · by_cases c4 : x ≤ N / 3
          · right; right; left; omega
          · by_cases c5 : x ≤ N / 2
            · left; left; right; exact ⟨hx, by omega, c5⟩
            · by_cases c6 : x ≤ 3 * (2 * N / 9)
              · left; left; left; right; exact ⟨hx, by omega, c6⟩
              · by_cases c7 : x ≤ 2 * (N / 3)
                · right; right; right; omega
                · by_cases c8 : x ≤ 2 * (N / 2)
                  · left; right; exact ⟨hx, by omega, c8⟩
                  · right; right; right; right; right; omega
  have hG_card : G.card ≤ 5 := by
    dsimp only [G]
    calc _ ≤ ({N / 3, 2 * (N / 3) - 1, 2 * (N / 3), N} : Finset ℕ).card + 1 := card_insert_le _ _
      _ ≤ ({2 * (N / 3) - 1, 2 * (N / 3), N} : Finset ℕ).card + 2 := by
          linarith [card_insert_le (N / 3) ({2 * (N / 3) - 1, 2 * (N / 3), N} : Finset ℕ)]
      _ ≤ ({2 * (N / 3), N} : Finset ℕ).card + 3 := by
          linarith [card_insert_le (2 * (N / 3) - 1) ({2 * (N / 3), N} : Finset ℕ)]
      _ ≤ ({N} : Finset ℕ).card + 4 := by
          linarith [card_insert_le (2 * (N / 3)) ({N} : Finset ℕ)]
      _ = 5 := by simp
  have hcard_le : A.card ≤
      (A ∩ I1).card + (A ∩ J1).card + (A ∩ I2).card + (A ∩ J2).card +
      (A ∩ I3).card + (A ∩ J3).card + G.card := by
    calc A.card ≤ ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2) ∪ (A ∩ I3) ∪ (A ∩ J3) ∪ G).card :=
            card_le_card hcov
      _ ≤ ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2) ∪ (A ∩ I3) ∪ (A ∩ J3)).card + G.card :=
            card_union_le _ _
      _ ≤ ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2) ∪ (A ∩ I3)).card + (A ∩ J3).card + G.card := by
            linarith [card_union_le ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2) ∪ (A ∩ I3)) (A ∩ J3)]
      _ ≤ ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2)).card + (A ∩ I3).card + (A ∩ J3).card + G.card := by
            linarith [card_union_le ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2) ∪ (A ∩ J2)) (A ∩ I3)]
      _ ≤ ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2)).card + (A ∩ J2).card + (A ∩ I3).card + (A ∩ J3).card + G.card := by
            linarith [card_union_le ((A ∩ I1) ∪ (A ∩ J1) ∪ (A ∩ I2)) (A ∩ J2)]
      _ ≤ ((A ∩ I1) ∪ (A ∩ J1)).card + (A ∩ I2).card + (A ∩ J2).card + (A ∩ I3).card + (A ∩ J3).card + G.card := by
            linarith [card_union_le ((A ∩ I1) ∪ (A ∩ J1)) (A ∩ I2)]
      _ ≤ (A ∩ I1).card + (A ∩ J1).card + (A ∩ I2).card + (A ∩ J2).card + (A ∩ I3).card + (A ∩ J3).card + G.card := by
            linarith [card_union_le (A ∩ I1) (A ∩ J1)]
  dsimp only [I1, J1, I2, J2, I3, J3] at hcard_le
  omega

/-- **Exact `L5` Upper Bound for `u₀ = 1 / 9` (Real Form):**
    `(A.card : ℝ) ≤ (11 / 18 : ℝ) * (N : ℝ) + 13` for every CSF `A ⊆ Finset.Icc (N / 9 + 1) N`. -/
theorem upper_bound_u19 (N : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc (N / 9 + 1) N) (hcsf : Erdos867V2.ConsecutiveSumFree A) :
    (A.card : ℝ) ≤ (11 / 18 : ℝ) * (N : ℝ) + 13 := by
  have hnat : 18 * A.card ≤ 11 * N + 234 := upper_bound_u19_nat N A hsub hcsf
  have hR : 18 * (A.card : ℝ) ≤ 11 * (N : ℝ) + 234 := by exact_mod_cast hnat
  linarith

end UpperBoundU19
