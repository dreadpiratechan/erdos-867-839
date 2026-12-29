import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs

/-!
# General Level-5 Unrestricted de Bruijn Flow Upper-Bound Engine (`UpperBoundDeBruijn.lean`)

Converts ANY exact integer-scaled weak-duality certificate of `build_exact_lp`
(`exact_rational_dual.py`) into a pure-Lean, unrestricted finite-`N` theorem:

  `∀ N : ℕ, ∀ A ⊆ Finset.Icc (c0 * N / G + 1) N, ConsecutiveSumFree A →`
    `(A.card : ℝ) ≤ (numB : ℝ) / (denB : ℝ) * (N : ℝ) + (C_cert : ℝ)`

Uses an `IntTree` binary-trie dual accumulator (depth `d`, `O(d)` update, zero sorting,
zero `native_decide`, zero `set_option`, zero `sorry`, zero custom axioms).
-/

namespace Erdos867DeBruijn

open Finset Erdos867V2

/-! ## 1. Cell Partition, Minimal Step, and Pure-`Init` Counting Lemmas -/

def cellPt (G N c : Nat) : Nat := c * N / G

def minStep (r0 r1 M : Nat) : Nat := (r1 + M - r0 % M - 1) % M + 1

lemma cellPt_mono {G N c₁ c₂ : Nat} (h : c₁ ≤ c₂) : cellPt G N c₁ ≤ cellPt G N c₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_right N h)

lemma cellPt_mul_lo {G N j c : Nat} (hG : 0 < G) (hj : 0 < j) :
    cellPt G N (j * c) < j * (cellPt G N c + 1) := by
  unfold cellPt
  have hlt : c * N < (c * N / G + 1) * G := by
    have hd := Nat.div_add_mod (c * N) G
    have hm := Nat.mod_lt (c * N) hG
    rw [add_mul, one_mul, mul_comm (c * N / G) G]; omega
  exact (Nat.div_lt_iff_lt_mul hG).mpr (by
    calc (j * c) * N = j * (c * N) := by ring
      _ < j * ((c * N / G + 1) * G) := Nat.mul_lt_mul_of_pos_left hlt hj
      _ = (j * (c * N / G + 1)) * G := by ring)

lemma cellPt_mul_hi {G N j c : Nat} (hG : 0 < G) :
    j * cellPt G N c ≤ cellPt G N (j * c) := by
  unfold cellPt
  refine (Nat.le_div_iff_mul_le hG).mpr ?_
  have hq := Nat.div_mul_le_self (c * N) G
  calc j * (c * N / G) * G = j * ((c * N / G) * G) := by ring
    _ ≤ j * (c * N) := Nat.mul_le_mul_left j hq
    _ = (j * c) * N := by ring

lemma cell_width_real_le {G N c : Nat} (hG : 0 < G) :
    ((cellPt G N (c + 1) - cellPt G N c : Nat) : ℝ) ≤ (N : ℝ) / (G : ℝ) + 1 := by
  have hGR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have h1 : (cellPt G N (c + 1) : ℝ) * (G : ℝ) ≤ ((c + 1) * N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ((c + 1) * N) G
  have h2 : (c * N : ℝ) < ((cellPt G N c : ℝ) + 1) * (G : ℝ) := by
    have hd := Nat.div_add_mod (c * N) G
    have hm := Nat.mod_lt (c * N) hG
    have hnat : c * N < (c * N / G + 1) * G := by
      rw [add_mul, one_mul, mul_comm (c * N / G) G]; omega
    exact_mod_cast hnat
  have hsub : ((cellPt G N (c + 1) - cellPt G N c : Nat) : ℝ) =
      (cellPt G N (c + 1) : ℝ) - (cellPt G N c : ℝ) := by
    rw [Nat.cast_sub (cellPt_mono (by omega))]
  rw [hsub]
  have hdiff : ((cellPt G N (c + 1) : ℝ) - (cellPt G N c : ℝ)) * (G : ℝ) ≤ (N : ℝ) + (G : ℝ) := by
    nlinarith
  have hle : ((cellPt G N (c + 1) : ℝ) - (cellPt G N c : ℝ)) ≤ ((N : ℝ) + (G : ℝ)) / (G : ℝ) :=
    (le_div_iff₀ hGR).mpr hdiff
  calc ((cellPt G N (c + 1) : ℝ) - (cellPt G N c : ℝ))
      ≤ ((N : ℝ) + (G : ℝ)) / (G : ℝ) := hle
    _ = (N : ℝ) / (G : ℝ) + 1 := by field_simp [ne_of_gt hGR]

lemma cell_width_divM_real_le {G M N c : Nat} (hG : 0 < G) (hM : 0 < M) :
    (((cellPt G N (c + 1) - cellPt G N c) / M + 1 : Nat) : ℝ) ≤
      (N : ℝ) / ((G * M : Nat) : ℝ) + 2 := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hGR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hdiv : (((cellPt G N (c + 1) - cellPt G N c) / M : Nat) : ℝ) * (M : ℝ) ≤
      ((cellPt G N (c + 1) - cellPt G N c : Nat) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ M
  have hw := cell_width_real_le (G := G) (N := N) (c := c) hG
  have hGM : ((G * M : Nat) : ℝ) = (G : ℝ) * (M : ℝ) := by push_cast; ring
  rw [Nat.cast_add, Nat.cast_one, hGM]
  have hqM : (((cellPt G N (c + 1) - cellPt G N c) / M : Nat) : ℝ) * (M : ℝ) ≤ (N : ℝ) / (G : ℝ) + 1 :=
    hdiv.trans hw
  have h1 : (((cellPt G N (c + 1) - cellPt G N c) / M : Nat) : ℝ) ≤ ((N : ℝ) / (G : ℝ) + 1) / (M : ℝ) :=
    (le_div_iff₀ hMR).mpr hqM
  have h1M : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMR]; exact_mod_cast hM
  have hsplit : ((N : ℝ) / (G : ℝ) + 1) / (M : ℝ) = (N : ℝ) / ((G : ℝ) * (M : ℝ)) + 1 / (M : ℝ) := by
    field_simp [ne_of_gt hGR, ne_of_gt hMR]
  linarith

lemma minStep_le_sub {M x y : Nat} (hM : 0 < M) (hxy : x < y) :
    minStep (x % M) (y % M) M ≤ y - x := by
  unfold minStep
  have hx := Nat.mod_lt x hM
  have hy := Nat.mod_lt y hM
  have h1 : (y - x) % M = (y % M + M - x % M) % M := by
    have hadd : ((y - x) % M + x % M) % M = y % M := by
      rw [← Nat.add_mod, show y - x + x = y by omega]
    have hlt : (y - x) % M < M := Nat.mod_lt _ hM
    by_cases hsum : (y - x) % M + x % M < M
    · rw [Nat.mod_eq_of_lt hsum] at hadd
      have : y % M + M - x % M = (y - x) % M + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
      have : y % M + M - x % M = (y - x) % M := by omega
      rw [this, Nat.mod_eq_of_lt hlt]
  have hd_pos : 0 < y - x := by omega
  have hmod_x : ((y - x) - 1) % M = (y % M + M - x % M - 1) % M := by
    by_cases hz : (y - x) % M = 0
    · have h0 : (y % M + M - x % M) % M = 0 := by omega
      obtain ⟨k1, hk1⟩ := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨k2, hk2⟩ := Nat.dvd_of_mod_eq_zero h0
      have hpos1 : 1 ≤ k1 := by
        by_contra h
        have hk0 : k1 = 0 := by omega
        rw [hk0, mul_zero] at hk1
        omega
      have hpos2 : 1 ≤ k2 := by
        by_contra h
        have hk0 : k2 = 0 := by omega
        rw [hk0, mul_zero] at hk2
        omega
      have he1 : y - x - 1 = (k1 - 1) * M + (M - 1) := by
        have hM1 : M * k1 = (k1 - 1) * M + M := by
          calc M * k1 = M * ((k1 - 1) + 1) := by rw [show k1 - 1 + 1 = k1 by omega]
            _ = (k1 - 1) * M + M := by rw [mul_add, mul_one, mul_comm]
        omega
      have he2 : y % M + M - x % M - 1 = (k2 - 1) * M + (M - 1) := by
        have hM2 : M * k2 = (k2 - 1) * M + M := by
          calc M * k2 = M * ((k2 - 1) + 1) := by rw [show k2 - 1 + 1 = k2 by omega]
            _ = (k2 - 1) * M + M := by rw [mul_add, mul_one, mul_comm]
        omega
      rw [he1, he2, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]
    · have hdm1 := Nat.div_add_mod (y - x) M
      have hdm2 := Nat.div_add_mod (y % M + M - x % M) M
      have he1 : y - x - 1 = M * ((y - x) / M) + ((y - x) % M - 1) := by omega
      have he2 : y % M + M - x % M - 1 = M * ((y % M + M - x % M) / M) + ((y % M + M - x % M) % M - 1) := by omega
      rw [he1, he2, Nat.mul_add_mod, Nat.mul_add_mod, h1]
  rw [Nat.mod_mod, ← hmod_x]
  have := Nat.mod_le (y - x - 1) M
  omega

lemma res_card_Ioc_le {a b M r : Nat} (hM : 0 < M) :
    ((Finset.Ioc a b).filter (fun x => x % M = r)).card ≤ (b - a) / M + 1 := by
  classical
  let S := (Finset.Ioc a b).filter (fun x => x % M = r)
  let f : Nat → Nat := fun x => (x - (a + 1)) / M
  have hf_inj : Set.InjOn f S := by
    intro x hx y hy hfeq
    simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_coe] at hx hy
    have hdx : M * f x + (x - (a + 1)) % M = x - (a + 1) := Nat.div_add_mod _ _
    have hdy : M * f y + (y - (a + 1)) % M = y - (a + 1) := Nat.div_add_mod _ _
    have hmod_eq : (x - (a + 1)) % M = (y - (a + 1)) % M := by
      have h1 : ((x - (a + 1)) % M + (a + 1) % M) % M = x % M := by
        rw [← Nat.add_mod, show x - (a + 1) + (a + 1) = x by omega]
      have h2 : ((y - (a + 1)) % M + (a + 1) % M) % M = y % M := by
        rw [← Nat.add_mod, show y - (a + 1) + (a + 1) = y by omega]
      have hrx := Nat.mod_lt (x - (a + 1)) hM; have hry := Nat.mod_lt (y - (a + 1)) hM
      have ha_lt := Nat.mod_lt (a + 1) hM
      rw [hx.2] at h1; rw [hy.2] at h2
      by_cases c1 : (x - (a + 1)) % M + (a + 1) % M < M <;>
      by_cases c2 : (y - (a + 1)) % M + (a + 1) % M < M
      · rw [Nat.mod_eq_of_lt c1] at h1; rw [Nat.mod_eq_of_lt c2] at h2; omega
      · rw [Nat.mod_eq_of_lt c1] at h1; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; rw [Nat.mod_eq_of_lt c2] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    have : x - (a + 1) = y - (a + 1) := by rw [← hdx, ← hdy, hfeq, hmod_eq]
    omega
  have hsub : S.image f ⊆ Finset.range ((b - a) / M + 1) := by
    intro k hk; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hx
    simp only [Finset.mem_range, f]
    have := Nat.div_le_div_right (c := M) (by omega : x - (a + 1) ≤ b - a); omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.range ((b - a) / M + 1)).card := Finset.card_le_card hsub
    _ = (b - a) / M + 1 := Finset.card_range _

/-! ## 2. Discrete Consecutive `j`-Sum Injections & De Bruijn Flows -/

lemma consec_j_res_le {A : Finset Nat} (hcsf : ConsecutiveSumFree A)
    {a b j M s lo hi : Nat} (hj : 2 ≤ j) (hlo : lo < j * (a + 1)) (hhi : j * b ≤ hi) :
    let B := Finset.Ioc a b ∩ A
    let e := B.orderEmbOfFin rfl
    ((Finset.range (B.card - (j - 1))).filter (fun i =>
        ∃ h : i + (j - 1) < B.card, (∑ t : Fin j, e ⟨i + t.1, by omega⟩) % M = s)).card ≤
      ((Finset.Ioc lo hi \ A).filter (fun y => y % M = s)).card := by
  classical
  intro B e
  set Idx := (Finset.range (B.card - (j - 1))).filter (fun i =>
    ∃ h : i + (j - 1) < B.card, (∑ t : Fin j, e ⟨i + t.1, by omega⟩) % M = s)
  let f : Nat → Nat := fun i =>
    if h : i + (j - 1) < B.card then ∑ t : Fin j, e ⟨i + t.1, by omega⟩ else 0
  have he_mem : ∀ k : Fin B.card, e k ∈ B := fun k => B.orderEmbOfFin_mem rfl k
  have hlt_idx : ∀ i ∈ Idx, i + (j - 1) < B.card := fun i hi => (Finset.mem_filter.mp hi).2.1
  have hf_inj : Set.InjOn f Idx := by
    intro i₁ h1 i₂ h2 hfeq
    have hb1 := hlt_idx i₁ h1; have hb2 := hlt_idx i₂ h2
    have hlt_imp : ∀ u v : Nat, u + (j - 1) < B.card → v + (j - 1) < B.card → u < v → f u < f v :=
      fun u v hu hv huv => by
        simp only [f, dif_pos hu, dif_pos hv]
        exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun t _ => e.strictMono (by show u + t.1 < v + t.1; omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₁ i₂ hb1 hb2 hlt)
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₂ i₁ hb2 hb1 hgt)
  have hsub : Idx.image f ⊆ (Finset.Ioc lo hi \ A).filter (fun y => y % M = s) := by
    intro y hy; obtain ⟨i, hi_idx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hbi, hmod_i⟩ := (Finset.mem_filter.mp hi_idx).2
    have hfi_eq : f i = ∑ t : Fin j, e ⟨i + t.1, by omega⟩ := dif_pos hbi
    have hlb : lo < f i := by
      rw [hfi_eq]
      have : j * (a + 1) ≤ ∑ t : Fin j, e ⟨i + t.1, by omega⟩ := by
        calc j * (a + 1) = ∑ _t : Fin j, (a + 1) := by simp
          _ ≤ _ := Finset.sum_le_sum fun t _ => by
            have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i + t.1, by omega⟩)).1).1; omega
      omega
    have hub : f i ≤ hi := by
      rw [hfi_eq]
      have : ∑ t : Fin j, e ⟨i + t.1, by omega⟩ ≤ j * b := by
        calc _ ≤ ∑ _t : Fin j, b := Finset.sum_le_sum fun t _ =>
              (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i + t.1, by omega⟩)).1).2
          _ = j * b := by simp
      omega
    have hnotA : f i ∉ A := by
      intro hmemA
      set p := e ⟨i, by omega⟩; set q := e ⟨i + (j - 1), by omega⟩
      have hIcc_eq : Finset.Icc p q ∩ A = Finset.univ.image (fun t : Fin j => e ⟨i + t.1, by omega⟩) := by
        ext x; constructor
        · intro hx; obtain ⟨hxI, hxA⟩ := Finset.mem_inter.mp hx
          have hxp := (Finset.mem_Icc.mp hxI).1; have hxq := (Finset.mem_Icc.mp hxI).2
          have hp_lo := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i, by omega⟩)).1).1
          have hq_hi := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i + (j - 1), by omega⟩)).1).2
          have hxB : x ∈ B := Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hxA⟩
          obtain ⟨k, rfl⟩ := (by rwa [Finset.range_orderEmbOfFin] : x ∈ Set.range e)
          have hk1 : i ≤ k.1 := by
            by_contra hlt; push_neg at hlt; have := e.strictMono (show k < ⟨i, by omega⟩ from hlt); omega
          have hk2 : k.1 ≤ i + (j - 1) := by
            by_contra hgt; push_neg at hgt; have := e.strictMono (show ⟨i + (j - 1), by omega⟩ < k from hgt); omega
          exact Finset.mem_image.mpr ⟨⟨k.1 - i, by omega⟩, Finset.mem_univ _, by
            congr 1; apply Fin.ext; change i + (k.1 - i) = k.1; omega⟩
        · intro hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr
            ⟨e.monotone (by show i ≤ i + t.1; omega), e.monotone (by show i + t.1 ≤ i + (j - 1); omega)⟩,
            (Finset.mem_inter.mp (he_mem _)).2⟩
      have hinj_t : Function.Injective (fun t : Fin j => e ⟨i + t.1, by omega⟩) := fun t₁ t₂ ht => by
        have := e.injective ht; apply Fin.ext; simp only [Fin.mk.injEq] at this; omega
      have hcard_blk : 2 ≤ (Finset.Icc p q ∩ A).card := by
        rw [hIcc_eq, Finset.card_image_of_injective _ hinj_t]; simp; omega
      have hsum_blk : ∑ x ∈ Finset.Icc p q ∩ A, x = f i := by
        rw [hIcc_eq, Finset.sum_image (fun t₁ _ t₂ _ ht => hinj_t ht), hfi_eq]
      exact hcsf p q hcard_blk (by rwa [hsum_blk])
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨hlb, hub⟩, hnotA⟩, by rwa [hfi_eq]⟩
  calc Idx.card = (Idx.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma consec_j_card_le {A : Finset Nat} (hcsf : ConsecutiveSumFree A)
    {a b j lo hi : Nat} (hj : 2 ≤ j) (hlo : lo < j * (a + 1)) (hhi : j * b ≤ hi) :
    (Finset.Ioc a b ∩ A).card ≤ (Finset.Ioc lo hi \ A).card + (j - 1) := by
  classical
  set B := Finset.Ioc a b ∩ A
  by_cases hsmall : B.card < j
  · omega
  let e := B.orderEmbOfFin rfl
  let m := B.card - (j - 1)
  let f : Fin m → Nat := fun i => ∑ t : Fin j, e ⟨i.1 + t.1, by omega⟩
  have he_mem : ∀ k : Fin B.card, e k ∈ B := fun k => B.orderEmbOfFin_mem rfl k
  have hf_inj : Function.Injective f := fun i₁ i₂ hfeq => by
    have hlt_imp : ∀ u v : Fin m, u.1 < v.1 → f u < f v := fun u v huv =>
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun t _ => e.strictMono (by show u.1 + t.1 < v.1 + t.1; omega))
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₁ i₂ hlt)
    · exact lt_irrefl _ (hfeq ▸ hlt_imp i₂ i₁ hgt)
  have hsub : Finset.univ.image f ⊆ Finset.Ioc lo hi \ A := by
    intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have hlb : lo < f i := by
      have : j * (a + 1) ≤ f i := by
        calc j * (a + 1) = ∑ _t : Fin j, (a + 1) := by simp
          _ ≤ f i := Finset.sum_le_sum fun t _ => by
            have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + t.1, by omega⟩)).1).1; omega
      omega
    have hub : f i ≤ hi := by
      have : f i ≤ j * b := by
        calc f i ≤ ∑ _t : Fin j, b := Finset.sum_le_sum fun t _ =>
              (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + t.1, by omega⟩)).1).2
          _ = j * b := by simp
      omega
    have hnotA : f i ∉ A := by
      intro hmemA
      set p := e ⟨i.1, by omega⟩; set q := e ⟨i.1 + (j - 1), by omega⟩
      have hIcc_eq : Finset.Icc p q ∩ A = Finset.univ.image (fun t : Fin j => e ⟨i.1 + t.1, by omega⟩) := by
        ext x; constructor
        · intro hx; obtain ⟨hxI, hxA⟩ := Finset.mem_inter.mp hx
          have hxp := (Finset.mem_Icc.mp hxI).1; have hxq := (Finset.mem_Icc.mp hxI).2
          have hp_lo := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1, by omega⟩)).1).1
          have hq_hi := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (he_mem ⟨i.1 + (j - 1), by omega⟩)).1).2
          have hxB : x ∈ B := Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hxA⟩
          obtain ⟨k, rfl⟩ := (by rwa [Finset.range_orderEmbOfFin] : x ∈ Set.range e)
          have hk1 : i.1 ≤ k.1 := by
            by_contra hlt; push_neg at hlt; have := e.strictMono (show k < ⟨i.1, by omega⟩ from hlt); omega
          have hk2 : k.1 ≤ i.1 + (j - 1) := by
            by_contra hgt; push_neg at hgt; have := e.strictMono (show ⟨i.1 + (j - 1), by omega⟩ < k from hgt); omega
          exact Finset.mem_image.mpr ⟨⟨k.1 - i.1, by omega⟩, Finset.mem_univ _, by
            congr 1; apply Fin.ext; change i.1 + (k.1 - i.1) = k.1; omega⟩
        · intro hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr
            ⟨e.monotone (by show i.1 ≤ i.1 + t.1; omega), e.monotone (by show i.1 + t.1 ≤ i.1 + (j - 1); omega)⟩,
            (Finset.mem_inter.mp (he_mem _)).2⟩
      have hinj_t : Function.Injective (fun t : Fin j => e ⟨i.1 + t.1, by omega⟩) := fun t₁ t₂ ht => by
        have := e.injective ht; apply Fin.ext; simp only [Fin.mk.injEq] at this; omega
      have hcard_blk : 2 ≤ (Finset.Icc p q ∩ A).card := by
        rw [hIcc_eq, Finset.card_image_of_injective _ hinj_t]; simp; omega
      have hsum_blk : ∑ x ∈ Finset.Icc p q ∩ A, x = f i := by
        rw [hIcc_eq, Finset.sum_image (fun t₁ _ t₂ _ ht => hinj_t ht)]
      exact hcsf p q hcard_blk (by rwa [hsum_blk])
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨hlb, hub⟩, hnotA⟩
  have hm_le : m ≤ (Finset.Ioc lo hi \ A).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

noncomputable def eVar (G M N : Nat) (A : Finset Nat) (c r : Nat) : Int :=
  (((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).filter (fun x => x % M = r)).card : Int)

noncomputable def fVar (G M N : Nat) (A : Finset Nat) (c s : Nat) : Int :=
  (((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) \ A).filter (fun x => x % M = s)).card : Int)

noncomputable def zNat (G M N : Nat) (A : Finset Nat) (c r0 r1 : Nat) : Nat :=
  let B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  let e := B.orderEmbOfFin rfl
  ((Finset.range (B.card - 1)).filter (fun i =>
    ∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1)).card

noncomputable def zVar (G M N : Nat) (A : Finset Nat) (c r0 r1 : Nat) : Int :=
  (zNat G M N A c r0 r1 : Int)

noncomputable def wNat (G M N : Nat) (A : Finset Nat) (c r0 r1 r2 : Nat) : Nat :=
  let B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  let e := B.orderEmbOfFin rfl
  ((Finset.range (B.card - 2)).filter (fun i =>
    ∃ h : i + 2 < B.card,
      e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, by omega⟩ % M = r1 ∧ e ⟨i + 2, h⟩ % M = r2)).card

noncomputable def wVar (G M N : Nat) (A : Finset Nat) (c r0 r1 r2 : Nat) : Int :=
  (wNat G M N A c r0 r1 r2 : Int)

private lemma sum_filter_range_eq {n M : Nat} (g : Nat → Nat) (hg : ∀ i < n, g i < M) (P : Nat → Prop)
    [DecidablePred P] :
    ∑ r ∈ Finset.range M, ((Finset.range n).filter (fun i => P i ∧ g i = r)).card =
      ((Finset.range n).filter P).card := by
  classical
  have h1 : ∀ r ∈ Finset.range M, ((Finset.range n).filter (fun i => P i ∧ g i = r)) =
      ((Finset.range n).filter P).filter (fun i => g i = r) := fun r _ => by
    ext i; simp only [Finset.mem_filter, and_assoc]
  rw [Finset.sum_congr rfl (fun r hr => congrArg Finset.card (h1 r hr))]
  exact (Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_range.mpr (hg i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)))).symm

private lemma e_card_eq_range {G M N c r : Nat} {A : Finset Nat} :
    ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).filter (fun x => x % M = r)).card =
      let B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
      let e := B.orderEmbOfFin rfl
      ((Finset.range B.card).filter (fun i => ∃ h : i < B.card, e ⟨i, h⟩ % M = r)).card := by
  classical
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let S := (Finset.range B.card).filter (fun i => ∃ h : i < B.card, e ⟨i, h⟩ % M = r)
  let φ : Nat → Nat := fun i => if h : i < B.card then e ⟨i, h⟩ else 0
  have hbij : B.filter (fun x => x % M = r) = S.image φ := by
    ext x; constructor
    · intro hx; obtain ⟨hxB, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, rfl⟩ := (by rwa [Finset.range_orderEmbOfFin] : x ∈ Set.range e)
      exact Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, hxm⟩, by simp [φ, k.2]⟩
    · intro hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hbi, hxm⟩ := (Finset.mem_filter.mp hi).2
      simp only [φ, dif_pos hbi]
      exact Finset.mem_filter.mpr ⟨B.orderEmbOfFin_mem rfl ⟨i, hbi⟩, hxm⟩
  rw [hbij, Finset.card_image_of_injOn (fun i₁ h1 i₂ h2 heq => by
    have lt1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.1
    have lt2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.1
    simp only [φ, dif_pos lt1, dif_pos lt2] at heq
    exact congrArg Fin.val (e.injective heq))]

lemma z_out_bounds {G M N c r0 : Nat} {A : Finset Nat} (hM : 0 < M) :
    eVar G M N A c r0 - 1 ≤ ∑ r1 ∈ Finset.range M, zVar G M N A c r0 r1 ∧
    ∑ r1 ∈ Finset.range M, zVar G M N A c r0 r1 ≤ eVar G M N A c r0 := by
  classical
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun i => ∃ h : i < B.card, e ⟨i, h⟩ % M = r0
  let g : Nat → Nat := fun i => if h : i + 1 < B.card then e ⟨i + 1, h⟩ % M else 0
  have hsum_nat : ∑ r1 ∈ Finset.range M, zNat G M N A c r0 r1 = ((Finset.range (B.card - 1)).filter P).card := by
    have heq_f : ∀ r1 ∈ Finset.range M,
        zNat G M N A c r0 r1 = ((Finset.range (B.card - 1)).filter (fun i => P i ∧ g i = r1)).card := by
      intro r1 _
      unfold zNat; dsimp only; congr 1; ext i; constructor
      · intro hi
        obtain ⟨hmem, h1, hp0, hp1⟩ := Finset.mem_filter.mp hi
        have h1' : i + 1 < B.card := h1
        exact Finset.mem_filter.mpr ⟨hmem, ⟨by omega, hp0⟩, by dsimp only [g]; rw [dif_pos h1']; exact hp1⟩
      · intro hi
        obtain ⟨hmem, ⟨_, hp0⟩, hg1⟩ := Finset.mem_filter.mp hi
        have hlt := Finset.mem_range.mp hmem
        have h1 : i + 1 < B.card := by omega
        simp only [g, dif_pos h1] at hg1
        exact Finset.mem_filter.mpr ⟨hmem, h1, hp0, hg1⟩
    rw [Finset.sum_congr rfl heq_f]
    exact sum_filter_range_eq g (fun i hi => by simp only [g, dif_pos (by omega : i + 1 < B.card)]; exact Nat.mod_lt _ hM) P
  have hdiff : ((Finset.range (B.card - 1)).filter P).card ≤ ((Finset.range B.card).filter P).card ∧
      ((Finset.range B.card).filter P).card ≤ ((Finset.range (B.card - 1)).filter P).card + 1 := by
    by_cases h0 : B.card = 0
    · simp [h0]
    · have hsplit : Finset.range B.card = insert (B.card - 1) (Finset.range (B.card - 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
  have hcs : ∑ r1 ∈ Finset.range M, zVar G M N A c r0 r1 = (((Finset.range (B.card - 1)).filter P).card : Int) := by
    unfold zVar; rw [← Nat.cast_sum, hsum_nat]
  have hce : eVar G M N A c r0 = (((Finset.range B.card).filter P).card : Int) := by
    unfold eVar; exact_mod_cast (e_card_eq_range (G := G) (M := M) (N := N) (c := c) (r := r0) (A := A))
  rw [hcs, hce]; omega

lemma z_in_bounds {G M N c r1 : Nat} {A : Finset Nat} (hM : 0 < M) :
    eVar G M N A c r1 - 1 ≤ ∑ r0 ∈ Finset.range M, zVar G M N A c r0 r1 ∧
    ∑ r0 ∈ Finset.range M, zVar G M N A c r0 r1 ≤ eVar G M N A c r1 := by
  classical
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun j => ∃ h : j < B.card, e ⟨j, h⟩ % M = r1
  let g : Nat → Nat := fun i => if h : i < B.card then e ⟨i, h⟩ % M else 0
  have hsum_nat : ∑ r0 ∈ Finset.range M, zNat G M N A c r0 r1 = ((Finset.range (B.card - 1)).filter (fun i => P (i + 1))).card := by
    have heq_f : ∀ r0 ∈ Finset.range M,
        zNat G M N A c r0 r1 = ((Finset.range (B.card - 1)).filter (fun i => P (i + 1) ∧ g i = r0)).card := by
      intro r0 _
      unfold zNat; dsimp only; congr 1; ext i; constructor
      · intro hi
        obtain ⟨hmem, h1, hp0, hp1⟩ := Finset.mem_filter.mp hi
        have h0' : i < B.card := Nat.lt_of_succ_lt h1
        exact Finset.mem_filter.mpr ⟨hmem, ⟨h1, hp1⟩, by dsimp only [g]; rw [dif_pos h0']; exact hp0⟩
      · intro hi
        obtain ⟨hmem, ⟨h1, hp1⟩, hg0⟩ := Finset.mem_filter.mp hi
        have h0 : i < B.card := by omega
        simp only [g, dif_pos h0] at hg0
        exact Finset.mem_filter.mpr ⟨hmem, h1, hg0, hp1⟩
    rw [Finset.sum_congr rfl heq_f]
    exact sum_filter_range_eq g (fun i hi => by simp only [g, dif_pos (by omega : i < B.card)]; exact Nat.mod_lt _ hM) (fun i => P (i + 1))
  have hshift : ((Finset.range (B.card - 1)).filter (fun i => P (i + 1))).card = (((Finset.range B.card).erase 0).filter P).card := by
    have hbij : ((Finset.range B.card).erase 0).filter P = ((Finset.range (B.card - 1)).filter (fun i => P (i + 1))).image (· + 1) := by
      ext j; constructor
      · intro hj; obtain ⟨hjr, hjp⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj0, hjb⟩ := Finset.mem_erase.mp hjr
        have hlt := Finset.mem_range.mp hjb
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩, by omega⟩
      · intro hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, (Finset.mem_filter.mp hi).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have hdiff : (((Finset.range B.card).erase 0).filter P).card ≤ ((Finset.range B.card).filter P).card ∧
      ((Finset.range B.card).filter P).card ≤ (((Finset.range B.card).erase 0).filter P).card + 1 := by
    by_cases h0 : B.card = 0
    · simp [h0]
    · set R0 := (Finset.range B.card).erase 0
      have hsplit : Finset.range B.card = insert 0 R0 :=
        (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
      rw [hsplit, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [R0])]; omega
      · omega
  have hcs : ∑ r0 ∈ Finset.range M, zVar G M N A c r0 r1 = ((((Finset.range B.card).erase 0).filter P).card : Int) := by
    unfold zVar; rw [← Nat.cast_sum, hsum_nat, hshift]
  have hce : eVar G M N A c r1 = (((Finset.range B.card).filter P).card : Int) := by
    unfold eVar; exact_mod_cast (e_card_eq_range (G := G) (M := M) (N := N) (c := c) (r := r1) (A := A))
  rw [hcs, hce]; omega

lemma w_out_bounds {G M N c r0 r1 : Nat} {A : Finset Nat} (hM : 0 < M) :
    zVar G M N A c r0 r1 - 1 ≤ ∑ r2 ∈ Finset.range M, wVar G M N A c r0 r1 r2 ∧
    ∑ r2 ∈ Finset.range M, wVar G M N A c r0 r1 r2 ≤ zVar G M N A c r0 r1 := by
  classical
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun i => ∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1
  let g : Nat → Nat := fun i => if h : i + 2 < B.card then e ⟨i + 2, h⟩ % M else 0
  have hsum_nat : ∑ r2 ∈ Finset.range M, wNat G M N A c r0 r1 r2 = ((Finset.range (B.card - 2)).filter P).card := by
    have heq_f : ∀ r2 ∈ Finset.range M,
        wNat G M N A c r0 r1 r2 = ((Finset.range (B.card - 2)).filter (fun i => P i ∧ g i = r2)).card := by
      intro r2 _
      unfold wNat; dsimp only; congr 1; ext i; constructor
      · intro hi
        obtain ⟨hmem, h2, hp0, hp1, hp2⟩ := Finset.mem_filter.mp hi
        have h2' : i + 2 < B.card := h2
        exact Finset.mem_filter.mpr ⟨hmem, ⟨by omega, hp0, hp1⟩, by dsimp only [g]; rw [dif_pos h2']; exact hp2⟩
      · intro hi
        obtain ⟨hmem, ⟨_, hp0, hp1⟩, hg2⟩ := Finset.mem_filter.mp hi
        have hlt := Finset.mem_range.mp hmem
        have h2 : i + 2 < B.card := by omega
        simp only [g, dif_pos h2] at hg2
        exact Finset.mem_filter.mpr ⟨hmem, h2, hp0, hp1, hg2⟩
    rw [Finset.sum_congr rfl heq_f]
    exact sum_filter_range_eq g (fun i hi => by simp only [g, dif_pos (by omega : i + 2 < B.card)]; exact Nat.mod_lt _ hM) P
  have hdiff : ((Finset.range (B.card - 2)).filter P).card ≤ ((Finset.range (B.card - 1)).filter P).card ∧
      ((Finset.range (B.card - 1)).filter P).card ≤ ((Finset.range (B.card - 2)).filter P).card + 1 := by
    by_cases h1 : B.card ≤ 1
    · have : B.card - 1 = 0 := by omega
      have : B.card - 2 = 0 := by omega
      simp [*]
    · have hsplit : Finset.range (B.card - 1) = insert (B.card - 2) (Finset.range (B.card - 2)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hsplit, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]; omega
      · omega
  have hcs : ∑ r2 ∈ Finset.range M, wVar G M N A c r0 r1 r2 = (((Finset.range (B.card - 2)).filter P).card : Int) := by
    unfold wVar; rw [← Nat.cast_sum, hsum_nat]
  have hcz : zVar G M N A c r0 r1 = (((Finset.range (B.card - 1)).filter P).card : Int) := rfl
  rw [hcs, hcz]; omega

lemma w_in_bounds {G M N c r1 r2 : Nat} {A : Finset Nat} (hM : 0 < M) :
    zVar G M N A c r1 r2 - 1 ≤ ∑ r0 ∈ Finset.range M, wVar G M N A c r0 r1 r2 ∧
    ∑ r0 ∈ Finset.range M, wVar G M N A c r0 r1 r2 ≤ zVar G M N A c r1 r2 := by
  classical
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun j => ∃ h : j + 1 < B.card, e ⟨j, by omega⟩ % M = r1 ∧ e ⟨j + 1, h⟩ % M = r2
  let g : Nat → Nat := fun i => if h : i < B.card then e ⟨i, h⟩ % M else 0
  have hsum_nat : ∑ r0 ∈ Finset.range M, wNat G M N A c r0 r1 r2 = ((Finset.range (B.card - 2)).filter (fun i => P (i + 1))).card := by
    have heq_f : ∀ r0 ∈ Finset.range M,
        wNat G M N A c r0 r1 r2 = ((Finset.range (B.card - 2)).filter (fun i => P (i + 1) ∧ g i = r0)).card := by
      intro r0 _
      unfold wNat; dsimp only; congr 1; ext i; constructor
      · intro hi
        obtain ⟨hmem, h2, hp0, hp1, hp2⟩ := Finset.mem_filter.mp hi
        have h0' : i < B.card := by change i + 2 < B.card at h2; omega
        exact Finset.mem_filter.mpr ⟨hmem, ⟨h2, hp1, hp2⟩, by dsimp only [g]; rw [dif_pos h0']; exact hp0⟩
      · intro hi
        obtain ⟨hmem, ⟨h2, hp1, hp2⟩, hg0⟩ := Finset.mem_filter.mp hi
        have h0 : i < B.card := by omega
        simp only [g, dif_pos h0] at hg0
        exact Finset.mem_filter.mpr ⟨hmem, h2, hg0, hp1, hp2⟩
    rw [Finset.sum_congr rfl heq_f]
    exact sum_filter_range_eq g (fun i hi => by simp only [g, dif_pos (by omega : i < B.card)]; exact Nat.mod_lt _ hM) (fun i => P (i + 1))
  have hshift : ((Finset.range (B.card - 2)).filter (fun i => P (i + 1))).card = (((Finset.range (B.card - 1)).erase 0).filter P).card := by
    have hbij : ((Finset.range (B.card - 1)).erase 0).filter P = ((Finset.range (B.card - 2)).filter (fun i => P (i + 1))).image (· + 1) := by
      ext j; constructor
      · intro hj; obtain ⟨hjr, hjp⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj0, hjb⟩ := Finset.mem_erase.mp hjr
        have hlt := Finset.mem_range.mp hjb
        exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩, by omega⟩
      · intro hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, (Finset.mem_filter.mp hi).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have hdiff : (((Finset.range (B.card - 1)).erase 0).filter P).card ≤ ((Finset.range (B.card - 1)).filter P).card ∧
      ((Finset.range (B.card - 1)).filter P).card ≤ (((Finset.range (B.card - 1)).erase 0).filter P).card + 1 := by
    by_cases h1 : B.card ≤ 1
    · have : B.card - 1 = 0 := by omega
      simp [*]
    · set R0 := (Finset.range (B.card - 1)).erase 0
      have hsplit : Finset.range (B.card - 1) = insert 0 R0 :=
        (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
      rw [hsplit, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [R0])]; omega
      · omega
  have hcs : ∑ r0 ∈ Finset.range M, wVar G M N A c r0 r1 r2 = ((((Finset.range (B.card - 1)).erase 0).filter P).card : Int) := by
    unfold wVar; rw [← Nat.cast_sum, hsum_nat, hshift]
  have hcz : zVar G M N A c r1 r2 = (((Finset.range (B.card - 1)).filter P).card : Int) := rfl
  rw [hcs, hcz]; omega

lemma step_z_le {G M N c : Nat} {A : Finset Nat} (hM : 0 < M) :
    ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, (minStep r0 r1 M : Int) * zVar G M N A c r0 r1 ≤
      ((cellPt G N (c + 1) - cellPt G N c : Nat) : Int) := by
  classical
  set a := cellPt G N c; set b := cellPt G N (c + 1)
  set B := Finset.Ioc a b ∩ A
  set e := B.orderEmbOfFin rfl
  have hnat : ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, minStep r0 r1 M * zNat G M N A c r0 r1 ≤ b - a := by
    let stepAt : Nat → Nat := fun i =>
      if h : i + 1 < B.card then minStep (e ⟨i, by omega⟩ % M) (e ⟨i + 1, h⟩ % M) M else 0
    have hcell : ∀ r0 ∈ Finset.range M, ∀ r1 ∈ Finset.range M,
        minStep r0 r1 M * zNat G M N A c r0 r1 =
          ∑ i ∈ Finset.range (B.card - 1),
            if (∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1) then stepAt i else 0 := by
      intro r0 _ r1 _
      unfold zNat
      rw [← Finset.sum_filter]
      have hconst : ∀ i ∈ (Finset.range (B.card - 1)).filter (fun i =>
          ∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1),
          stepAt i = minStep r0 r1 M := fun i hi => by
        obtain ⟨h1, hm0, hm1⟩ := (Finset.mem_filter.mp hi).2
        simp only [stepAt, dif_pos h1, hm0, hm1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrewrite : ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, minStep r0 r1 M * zNat G M N A c r0 r1 =
        ∑ i ∈ Finset.range (B.card - 1), stepAt i := by
      calc _ = ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, ∑ i ∈ Finset.range (B.card - 1),
                if (∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1) then stepAt i else 0 :=
              Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun r1 hr1 => hcell r0 hr0 r1 hr1
        _ = ∑ r0 ∈ Finset.range M, ∑ i ∈ Finset.range (B.card - 1), ∑ r1 ∈ Finset.range M,
              if (∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1) then stepAt i else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i ∈ Finset.range (B.card - 1), ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M,
              if (∃ h : i + 1 < B.card, e ⟨i, by omega⟩ % M = r0 ∧ e ⟨i + 1, h⟩ % M = r1) then stepAt i else 0 :=
            Finset.sum_comm
        _ = ∑ i ∈ Finset.range (B.card - 1), stepAt i :=
            Finset.sum_congr rfl fun i hi => by
              have h1 : i + 1 < B.card := by have := Finset.mem_range.mp hi; omega
              rw [Finset.sum_eq_single (e ⟨i, by omega⟩ % M)
                (fun r0 _ hne => Finset.sum_eq_zero fun r1 _ => if_neg (fun ⟨_, hm0, _⟩ => hne hm0.symm))
                (fun h => (h (Finset.mem_range.mpr (Nat.mod_lt _ hM))).elim)]
              rw [Finset.sum_eq_single (e ⟨i + 1, h1⟩ % M)
                (fun r1 _ hne => if_neg (fun ⟨_, _, hm1⟩ => hne hm1.symm))
                (fun h => (h (Finset.mem_range.mpr (Nat.mod_lt _ hM))).elim)]
              rw [if_pos ⟨h1, rfl, rfl⟩]
    rw [hrewrite]
    have htele : ∀ k, k ≤ B.card - 1 →
        ∑ i ∈ Finset.range k, stepAt i ≤
          if h : k < B.card then e ⟨k, h⟩ - e ⟨0, by omega⟩ else 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt1 : k + 1 < B.card := by omega
        have hlt0 : k < B.card := by omega
        have hih := ih (by omega); simp only [dif_pos hlt0] at hih
        simp only [Finset.sum_range_succ, dif_pos hlt1]
        have hstep : stepAt k ≤ e ⟨k + 1, hlt1⟩ - e ⟨k, hlt0⟩ := by
          simp only [stepAt, dif_pos hlt1]
          exact minStep_le_sub hM (e.strictMono (by show k < k + 1; omega))
        have hmono : e ⟨0, by omega⟩ ≤ e ⟨k, hlt0⟩ := e.monotone (by show 0 ≤ k; omega)
        have hmono2 : e ⟨k, hlt0⟩ ≤ e ⟨k + 1, hlt1⟩ := e.monotone (by show k ≤ k + 1; omega)
        omega
    by_cases h0 : B.card = 0
    · simp [h0]
    · have hbd := htele (B.card - 1) le_rfl
      have hlt : B.card - 1 < B.card := by omega
      simp only [dif_pos hlt] at hbd
      have hlo : a < e ⟨0, by omega⟩ :=
        (Finset.mem_Ioc.mp (Finset.mem_inter.mp (B.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).1).1
      have hhi : e ⟨B.card - 1, hlt⟩ ≤ b :=
        (Finset.mem_Ioc.mp (Finset.mem_inter.mp (B.orderEmbOfFin_mem rfl ⟨B.card - 1, hlt⟩)).1).2
      omega
  unfold zVar; exact_mod_cast hnat

/-- Cell-level upper bound on `((Ioc (p t) (p (t+1)) \ A).filter (· % M = s)).card` in `ℝ`. -/
private lemma sdiff_res_real_le {G M N c0 half t s : Nat} {A : Finset Nat} (hG : 0 < G) (hM : 0 < M) :
    (((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) ≤
      (if t < half then (if c0 ≤ t then -(eVar G M N A t s : ℝ) + ((N : ℝ) / ((G * M : Nat) : ℝ) + 2)
                         else ((N : ℝ) / ((G * M : Nat) : ℝ) + 2))
       else (fVar G M N A t s : ℝ)) := by
  classical
  split_ifs with h1 h2
  · have hpart := Finset.card_inter_add_card_sdiff ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))).filter (fun y => y % M = s)) A
    have hres := res_card_Ioc_le (a := cellPt G N t) (b := cellPt G N (t + 1)) (M := M) (r := s) hM
    have hi_eq : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))).filter (fun y => y % M = s) ∩ A) =
        (Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) ∩ A).filter (fun y => y % M = s) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    have hs_eq : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))).filter (fun y => y % M = s) \ A) =
        (Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s) := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hi_eq, hs_eq] at hpart
    have hnat : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s)).card +
        ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) ∩ A).filter (fun y => y % M = s)).card ≤
        (cellPt G N (t + 1) - cellPt G N t) / M + 1 := by omega
    have hR : (((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) +
        (eVar G M N A t s : ℝ) ≤ (((cellPt G N (t + 1) - cellPt G N t) / M + 1 : Nat) : ℝ) := by
      unfold eVar; push_cast; exact_mod_cast hnat
    linarith [cell_width_divM_real_le (G := G) (M := M) (N := N) (c := t) hG hM]
  · have hnat : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s)).card ≤
        (cellPt G N (t + 1) - cellPt G N t) / M + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset (s := Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))) (t := A)))).trans
        (res_card_Ioc_le (a := cellPt G N t) (b := cellPt G N (t + 1)) (M := M) (r := s) hM)
    have hR : (((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) ≤
        (((cellPt G N (t + 1) - cellPt G N t) / M + 1 : Nat) : ℝ) := by exact_mod_cast hnat
    linarith [cell_width_divM_real_le (G := G) (M := M) (N := N) (c := t) hG hM]
  · unfold fVar; push_cast; rfl

private lemma sdiff_range_sum {G N : Nat} {A : Finset Nat} (P : Nat → Prop) [DecidablePred P] :
    ∀ lo len, ((Finset.Ioc (cellPt G N lo) (cellPt G N (lo + len)) \ A).filter P).card =
      ∑ dt ∈ Finset.range len, ((Finset.Ioc (cellPt G N (lo + dt)) (cellPt G N (lo + dt + 1)) \ A).filter P).card
  | _, 0 => by simp
  | lo, len + 1 => by
    rw [Finset.sum_range_succ, ← sdiff_range_sum P lo len]
    have hm1 := cellPt_mono (G := G) (N := N) (by omega : lo ≤ lo + len)
    have hm2 := cellPt_mono (G := G) (N := N) (by omega : lo + len ≤ lo + len + 1)
    have heq_idx : lo + (len + 1) = lo + len + 1 := by omega
    rw [heq_idx]
    have hun : (Finset.Ioc (cellPt G N lo) (cellPt G N (lo + len + 1)) \ A).filter P =
        (Finset.Ioc (cellPt G N lo) (cellPt G N (lo + len)) \ A).filter P ∪
        (Finset.Ioc (cellPt G N (lo + len)) (cellPt G N (lo + len + 1)) \ A).filter P := by
      ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hna⟩, hp⟩; by_cases hy : y ≤ cellPt G N (lo + len)
        · exact Or.inl ⟨⟨⟨h1, hy⟩, hna⟩, hp⟩
        · exact Or.inr ⟨⟨⟨by omega, h2⟩, hna⟩, hp⟩
      · rintro (⟨⟨⟨h1, h2⟩, hna⟩, hp⟩ | ⟨⟨⟨h1, h2⟩, hna⟩, hp⟩) <;> exact ⟨⟨⟨by omega, by omega⟩, hna⟩, hp⟩
    have hdj : Disjoint ((Finset.Ioc (cellPt G N lo) (cellPt G N (lo + len)) \ A).filter P)
        ((Finset.Ioc (cellPt G N (lo + len)) (cellPt G N (lo + len + 1)) \ A).filter P) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc] at hy1 hy2; omega
    rw [hun, Finset.card_union_of_disjoint hdj]

lemma j2_res_real_le {G M N c0 half c s : Nat} {A : Finset Nat} (hcsf : ConsecutiveSumFree A)
    (hG : 0 < G) (hM : 0 < M) (hs : s < M) :
    (∑ r0 ∈ Finset.range M, (zVar G M N A c r0 ((s + M - r0) % M) : ℝ)) +
      (∑ dt ∈ Finset.range 2,
        let t := 2 * c + dt
        if t < half then (if c0 ≤ t then (eVar G M N A t s : ℝ) else 0) else -(fVar G M N A t s : ℝ)) ≤
      ((Finset.range 2).filter (fun dt => 2 * c + dt < half)).card * ((N : ℝ) / ((G * M : Nat) : ℝ) + 2) := by
  classical
  have hcon := consec_j_res_le hcsf (a := cellPt G N c) (b := cellPt G N (c + 1)) (lo := cellPt G N (2 * c)) (hi := cellPt G N (2 * (c + 1))) (j := 2) (M := M) (s := s) (by omega)
    (cellPt_mul_lo hG (by omega)) (cellPt_mul_hi hG)
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun i => ∃ h : i + 1 < B.card, (∑ t : Fin 2, e ⟨i + t.1, by omega⟩) % M = s
  let g : Nat → Nat := fun i => if h : i < B.card then e ⟨i, h⟩ % M else 0
  have hsum_eq : ∑ r0 ∈ Finset.range M, zNat G M N A c r0 ((s + M - r0) % M) =
      ((Finset.range (B.card - 1)).filter P).card := by
    have heq_f : ∀ r0 ∈ Finset.range M,
        zNat G M N A c r0 ((s + M - r0) % M) = ((Finset.range (B.card - 1)).filter (fun i => P i ∧ g i = r0)).card := by
      intro r0 hr0; have hr0_lt := Finset.mem_range.mp hr0
      unfold zNat; dsimp only; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range, P, g]
      constructor
      · rintro ⟨hi, h1, hp0, hp1⟩
        have h1' : i + 1 < B.card := h1
        have h0' : i < B.card := Nat.lt_of_succ_lt h1'
        refine ⟨hi, ⟨h1, ?_⟩, by rw [dif_pos h0']; exact hp0⟩
        rw [Fin.sum_univ_two]
        change (e ⟨i, h0'⟩ + e ⟨i + 1, h1'⟩) % M = s
        rw [Nat.add_mod, hp0, hp1, Nat.add_mod_mod, show r0 + (s + M - r0) = s + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs]
      · rintro ⟨hi, ⟨h1, hp1⟩, hg0⟩
        have h0 : i < B.card := Nat.lt_of_succ_lt h1
        rw [dif_pos h0] at hg0
        refine ⟨hi, h1, hg0, ?_⟩
        rw [Fin.sum_univ_two] at hp1
        have hp1' : (e ⟨i, h0⟩ + e ⟨i + 1, h1⟩) % M = s := hp1
        rw [Nat.add_mod, hg0] at hp1'
        have ha_lt := Nat.mod_lt (e ⟨i + 1, h1⟩) hM
        change e ⟨i + 1, h1⟩ % M = (s + M - r0) % M
        by_cases hsum : r0 + e ⟨i + 1, h1⟩ % M < M
        · rw [Nat.mod_eq_of_lt hsum] at hp1'
          rw [show s + M - r0 = e ⟨i + 1, h1⟩ % M + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hp1'
          rw [show s + M - r0 = e ⟨i + 1, h1⟩ % M by omega, Nat.mod_eq_of_lt ha_lt]
    rw [Finset.sum_congr rfl heq_f]
    exact sum_filter_range_eq g (fun i hi => by simp only [g, dif_pos (by omega : i < B.card)]; exact Nat.mod_lt _ hM) P
  have hle_rhs : ∑ r0 ∈ Finset.range M, zNat G M N A c r0 ((s + M - r0) % M) ≤
      ∑ dt ∈ Finset.range 2, ((Finset.Ioc (cellPt G N (2 * c + dt)) (cellPt G N (2 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card := by
    rw [hsum_eq, ← sdiff_range_sum (fun y => y % M = s) (2 * c) 2]
    exact hcon
  have hR1 : ∑ r0 ∈ Finset.range M, (zVar G M N A c r0 ((s + M - r0) % M) : ℝ) ≤
      ∑ dt ∈ Finset.range 2, (((Finset.Ioc (cellPt G N (2 * c + dt)) (cellPt G N (2 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) := by
    unfold zVar; exact_mod_cast hle_rhs
  have hR2 : ∑ dt ∈ Finset.range 2, (((Finset.Ioc (cellPt G N (2 * c + dt)) (cellPt G N (2 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) ≤
      ∑ dt ∈ Finset.range 2,
        ((if 2 * c + dt < half then (if c0 ≤ 2 * c + dt then -(eVar G M N A (2 * c + dt) s : ℝ) else 0) else (fVar G M N A (2 * c + dt) s : ℝ)) +
         (if 2 * c + dt < half then (N : ℝ) / ((G * M : Nat) : ℝ) + 2 else 0)) := by
    refine Finset.sum_le_sum fun dt _ => ?_
    have hb := sdiff_res_real_le (G := G) (M := M) (N := N) (c0 := c0) (half := half) (t := 2 * c + dt) (s := s) (A := A) hG hM
    split_ifs at hb ⊢ <;> linarith
  have hcount : ∑ dt ∈ Finset.range 2, (if 2 * c + dt < half then (N : ℝ) / ((G * M : Nat) : ℝ) + 2 else 0) =
      ((Finset.range 2).filter (fun dt => 2 * c + dt < half)).card * ((N : ℝ) / ((G * M : Nat) : ℝ) + 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hneg : ∑ dt ∈ Finset.range 2,
        (if 2 * c + dt < half then (if c0 ≤ 2 * c + dt then -(eVar G M N A (2 * c + dt) s : ℝ) else 0) else (fVar G M N A (2 * c + dt) s : ℝ)) =
      -(∑ dt ∈ Finset.range 2,
        (if 2 * c + dt < half then (if c0 ≤ 2 * c + dt then (eVar G M N A (2 * c + dt) s : ℝ) else 0) else -(fVar G M N A (2 * c + dt) s : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun dt _ => by split_ifs <;> ring
  rw [Finset.sum_add_distrib, hneg, hcount] at hR2
  linarith

lemma j3_res_real_le {G M N c0 half c s : Nat} {A : Finset Nat} (hcsf : ConsecutiveSumFree A)
    (hG : 0 < G) (hM : 0 < M) (hs : s < M) :
    (∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, (wVar G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) : ℝ)) +
      (∑ dt ∈ Finset.range 3,
        let t := 3 * c + dt
        if t < half then (if c0 ≤ t then (eVar G M N A t s : ℝ) else 0) else -(fVar G M N A t s : ℝ)) ≤
      ((Finset.range 3).filter (fun dt => 3 * c + dt < half)).card * ((N : ℝ) / ((G * M : Nat) : ℝ) + 2) := by
  classical
  have hcon := consec_j_res_le hcsf (a := cellPt G N c) (b := cellPt G N (c + 1)) (lo := cellPt G N (3 * c)) (hi := cellPt G N (3 * (c + 1))) (j := 3) (M := M) (s := s) (by omega)
    (cellPt_mul_lo hG (by omega)) (cellPt_mul_hi hG)
  set B := Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A
  set e := B.orderEmbOfFin rfl
  let P : Nat → Prop := fun i => ∃ h : i + 2 < B.card, (∑ t : Fin 3, e ⟨i + t.1, by omega⟩) % M = s
  let g0 : Nat → Nat := fun i => if h : i < B.card then e ⟨i, h⟩ % M else 0
  let g1 : Nat → Nat := fun i => if h : i + 1 < B.card then e ⟨i + 1, h⟩ % M else 0
  have hsum_eq : ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, wNat G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) =
      ((Finset.range (B.card - 2)).filter P).card := by
    have hinner : ∀ r0 ∈ Finset.range M,
        ∑ r1 ∈ Finset.range M, wNat G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) =
          ((Finset.range (B.card - 2)).filter (fun i => P i ∧ g0 i = r0)).card := by
      intro r0 hr0; have hr0_lt := Finset.mem_range.mp hr0
      have heq_f : ∀ r1 ∈ Finset.range M,
          wNat G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) =
            ((Finset.range (B.card - 2)).filter (fun i => (P i ∧ g0 i = r0) ∧ g1 i = r1)).card := by
        intro r1 hr1; have hr1_lt := Finset.mem_range.mp hr1
        unfold wNat; dsimp only; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range, P, g0, g1]
        constructor
        · rintro ⟨hi, h2, hp0, hp1, hp2⟩
          have h2' : i + 2 < B.card := h2
          have h1' : i + 1 < B.card := Nat.lt_of_succ_lt h2'
          have h0' : i < B.card := Nat.lt_of_succ_lt h1'
          refine ⟨hi, ⟨⟨h2, ?_⟩, by rw [dif_pos h0']; exact hp0⟩,
                  by rw [dif_pos h1']; exact hp1⟩
          rw [Fin.sum_univ_three]
          change (e ⟨i, h0'⟩ + e ⟨i + 1, h1'⟩ + e ⟨i + 2, h2'⟩) % M = s
          rw [Nat.add_mod, Nat.add_mod (e ⟨i, h0'⟩), hp0, hp1, hp2, Nat.mod_add_mod, Nat.add_mod_mod,
              show r0 + r1 + (s + 2 * M - r0 - r1) = s + M * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        · rintro ⟨hi, ⟨⟨h2, hp⟩, hg0⟩, hg1⟩
          have h2' : i + 2 < B.card := h2
          have h1 : i + 1 < B.card := Nat.lt_of_succ_lt h2'
          have h0 : i < B.card := Nat.lt_of_succ_lt h1
          rw [dif_pos h0] at hg0; rw [dif_pos h1] at hg1
          refine ⟨hi, h2, hg0, hg1, ?_⟩
          rw [Fin.sum_univ_three] at hp
          have hp' : (e ⟨i, h0⟩ + e ⟨i + 1, h1⟩ + e ⟨i + 2, h2'⟩) % M = s := hp
          have h2_lt := Nat.mod_lt (e ⟨i + 2, h2'⟩) hM
          have h12 : (r0 + r1 + e ⟨i + 2, h2'⟩ % M) % M = s := by
            have hadd : (e ⟨i, h0⟩ + e ⟨i + 1, h1⟩ + e ⟨i + 2, h2'⟩) % M =
                (r0 + r1 + e ⟨i + 2, h2'⟩ % M) % M := by
              rw [Nat.add_mod, Nat.add_mod (e ⟨i, h0⟩), hg0, hg1,
                  Nat.add_mod (r0 + r1), Nat.mod_mod]
            rw [← hadd, hp']
          have hdiv : (s + 2 * M - r0 - r1) % M = e ⟨i + 2, h2'⟩ % M := by
            set x := e ⟨i + 2, h2'⟩ % M
            have hlt_x : x < M := h2_lt
            have hsum_lt : r0 + r1 + x < M * 3 := by omega
            have hd := Nat.div_add_mod (r0 + r1 + x) M
            have hq_le : (r0 + r1 + x) / M ≤ 2 := by
              have : (r0 + r1 + x) / M < 3 := Nat.div_lt_of_lt_mul hsum_lt
              omega
            have hmul_sub : (2 - (r0 + r1 + x) / M) * M = 2 * M - M * ((r0 + r1 + x) / M) := by
              rw [Nat.sub_mul, mul_comm ((r0 + r1 + x) / M) M]
            have hq_le_2M : M * ((r0 + r1 + x) / M) ≤ 2 * M := by nlinarith
            have heq : s + 2 * M - r0 - r1 = x + (2 - (r0 + r1 + x) / M) * M := by omega
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2_lt]
          exact hdiv.symm
      rw [Finset.sum_congr rfl heq_f]
      exact sum_filter_range_eq g1 (fun i hi => by simp only [g1, dif_pos (by omega : i + 1 < B.card)]; exact Nat.mod_lt _ hM) _
    rw [Finset.sum_congr rfl hinner]
    exact sum_filter_range_eq g0 (fun i hi => by simp only [g0, dif_pos (by omega : i < B.card)]; exact Nat.mod_lt _ hM) P
  have hle_rhs : ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, wNat G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) ≤
      ∑ dt ∈ Finset.range 3, ((Finset.Ioc (cellPt G N (3 * c + dt)) (cellPt G N (3 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card := by
    rw [hsum_eq, ← sdiff_range_sum (fun y => y % M = s) (3 * c) 3]
    exact hcon
  have hR1 : ∑ r0 ∈ Finset.range M, ∑ r1 ∈ Finset.range M, (wVar G M N A c r0 r1 ((s + 2 * M - r0 - r1) % M) : ℝ) ≤
      ∑ dt ∈ Finset.range 3, (((Finset.Ioc (cellPt G N (3 * c + dt)) (cellPt G N (3 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) := by
    unfold wVar; exact_mod_cast hle_rhs
  have hR2 : ∑ dt ∈ Finset.range 3, (((Finset.Ioc (cellPt G N (3 * c + dt)) (cellPt G N (3 * c + dt + 1)) \ A).filter (fun y => y % M = s)).card : ℝ) ≤
      ∑ dt ∈ Finset.range 3,
        ((if 3 * c + dt < half then (if c0 ≤ 3 * c + dt then -(eVar G M N A (3 * c + dt) s : ℝ) else 0) else (fVar G M N A (3 * c + dt) s : ℝ)) +
         (if 3 * c + dt < half then (N : ℝ) / ((G * M : Nat) : ℝ) + 2 else 0)) := by
    refine Finset.sum_le_sum fun dt _ => ?_
    have hb := sdiff_res_real_le (G := G) (M := M) (N := N) (c0 := c0) (half := half) (t := 3 * c + dt) (s := s) (A := A) hG hM
    split_ifs at hb ⊢ <;> linarith
  have hcount : ∑ dt ∈ Finset.range 3, (if 3 * c + dt < half then (N : ℝ) / ((G * M : Nat) : ℝ) + 2 else 0) =
      ((Finset.range 3).filter (fun dt => 3 * c + dt < half)).card * ((N : ℝ) / ((G * M : Nat) : ℝ) + 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hneg : ∑ dt ∈ Finset.range 3,
        (if 3 * c + dt < half then (if c0 ≤ 3 * c + dt then -(eVar G M N A (3 * c + dt) s : ℝ) else 0) else (fVar G M N A (3 * c + dt) s : ℝ)) =
      -(∑ dt ∈ Finset.range 3,
        (if 3 * c + dt < half then (if c0 ≤ 3 * c + dt then (eVar G M N A (3 * c + dt) s : ℝ) else 0) else -(fVar G M N A (3 * c + dt) s : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun dt _ => by split_ifs <;> ring
  rw [Finset.sum_add_distrib, hneg, hcount] at hR2
  linarith

lemma sum_eVar_eq {G M N c : Nat} {A : Finset Nat} (hM : 0 < M) :
    ∑ r ∈ Finset.range M, eVar G M N A c r = ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).card : Int) := by
  classical
  have hnat : ∑ r ∈ Finset.range M, ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).filter (fun x => x % M = r)).card =
      (Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hM))).symm
  unfold eVar; exact_mod_cast hnat

lemma sum_fVar_eq {G M N c : Nat} {A : Finset Nat} (hM : 0 < M) :
    ∑ s ∈ Finset.range M, fVar G M N A c s = ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) \ A).card : Int) := by
  classical
  have hnat : ∑ s ∈ Finset.range M, ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) \ A).filter (fun x => x % M = s)).card =
      (Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) \ A).card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hM))).symm
  unfold fVar; exact_mod_cast hnat

lemma agg_j_real_le {G M N c0 half j c : Nat} {A : Finset Nat} (hcsf : ConsecutiveSumFree A)
    (hG : 0 < G) (hM : 0 < M) (hj : 2 ≤ j) :
    (∑ r ∈ Finset.range M, (eVar G M N A c r : ℝ)) +
      (∑ dt ∈ Finset.range j,
        let t := j * c + dt
        if t < half then (if c0 ≤ t then ∑ r ∈ Finset.range M, (eVar G M N A t r : ℝ) else 0)
        else -(∑ s ∈ Finset.range M, (fVar G M N A t s : ℝ))) ≤
      ((Finset.range j).filter (fun dt => j * c + dt < half)).card * ((N : ℝ) / (G : ℝ) + 1) + ((j - 1 : Nat) : ℝ) := by
  classical
  have hcon := consec_j_card_le hcsf (a := cellPt G N c) (b := cellPt G N (c + 1)) (lo := cellPt G N (j * c)) (hi := cellPt G N (j * (c + 1))) hj (cellPt_mul_lo hG (by omega)) (cellPt_mul_hi hG)
  rw [show j * (c + 1) = j * c + j by ring] at hcon
  have hsd := sdiff_range_sum (G := G) (N := N) (A := A) (fun _ => True) (j * c) j
  simp only [Finset.filter_true] at hsd
  rw [hsd] at hcon
  have hR1 : (∑ r ∈ Finset.range M, (eVar G M N A c r : ℝ)) ≤
      (∑ dt ∈ Finset.range j, ((Finset.Ioc (cellPt G N (j * c + dt)) (cellPt G N (j * c + dt + 1)) \ A).card : ℝ)) + ((j - 1 : Nat) : ℝ) := by
    have hs : ∑ r ∈ Finset.range M, (eVar G M N A c r : ℝ) = ((Finset.Ioc (cellPt G N c) (cellPt G N (c + 1)) ∩ A).card : ℝ) := by
      exact_mod_cast sum_eVar_eq (G := G) (M := M) (N := N) (c := c) (A := A) hM
    rw [hs]; exact_mod_cast hcon
  have hR2 : ∑ dt ∈ Finset.range j, ((Finset.Ioc (cellPt G N (j * c + dt)) (cellPt G N (j * c + dt + 1)) \ A).card : ℝ) ≤
      ∑ dt ∈ Finset.range j,
        ((if j * c + dt < half then (if c0 ≤ j * c + dt then -(∑ r ∈ Finset.range M, (eVar G M N A (j * c + dt) r : ℝ)) else 0)
          else (∑ s ∈ Finset.range M, (fVar G M N A (j * c + dt) s : ℝ))) +
         (if j * c + dt < half then (N : ℝ) / (G : ℝ) + 1 else 0)) := by
    refine Finset.sum_le_sum fun dt _ => ?_
    set t := j * c + dt
    have hse : ∑ r ∈ Finset.range M, (eVar G M N A t r : ℝ) = ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) ∩ A).card : ℝ) := by
      exact_mod_cast sum_eVar_eq hM
    have hsf : ∑ s ∈ Finset.range M, (fVar G M N A t s : ℝ) = ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).card : ℝ) := by
      exact_mod_cast sum_fVar_eq hM
    split_ifs with h1 h2
    · have hp := Finset.card_inter_add_card_sdiff (Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))) A
      rw [Nat.card_Ioc] at hp
      have hpR : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) ∩ A).card : ℝ) +
          ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).card : ℝ) =
          ((cellPt G N (t + 1) - cellPt G N t : Nat) : ℝ) := by exact_mod_cast hp
      linarith [cell_width_real_le (G := G) (N := N) (c := t) hG]
    · have hp : (Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).card ≤ cellPt G N (t + 1) - cellPt G N t := by
        simpa [Nat.card_Ioc] using Finset.card_le_card (Finset.sdiff_subset (s := Finset.Ioc (cellPt G N t) (cellPt G N (t + 1))) (t := A))
      have hpR : ((Finset.Ioc (cellPt G N t) (cellPt G N (t + 1)) \ A).card : ℝ) ≤ ((cellPt G N (t + 1) - cellPt G N t : Nat) : ℝ) := by exact_mod_cast hp
      linarith [cell_width_real_le (G := G) (N := N) (c := t) hG]
    · linarith
  have hcount : ∑ dt ∈ Finset.range j, (if j * c + dt < half then (N : ℝ) / (G : ℝ) + 1 else 0) =
      ((Finset.range j).filter (fun dt => j * c + dt < half)).card * ((N : ℝ) / (G : ℝ) + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hneg : ∑ dt ∈ Finset.range j,
        (if j * c + dt < half then (if c0 ≤ j * c + dt then -(∑ r ∈ Finset.range M, (eVar G M N A (j * c + dt) r : ℝ)) else 0)
         else (∑ s ∈ Finset.range M, (fVar G M N A (j * c + dt) s : ℝ))) =
      -(∑ dt ∈ Finset.range j,
        (if j * c + dt < half then (if c0 ≤ j * c + dt then ∑ r ∈ Finset.range M, (eVar G M N A (j * c + dt) r : ℝ) else 0)
         else -(∑ s ∈ Finset.range M, (fVar G M N A (j * c + dt) s : ℝ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun dt _ => by split_ifs <;> ring
  rw [Finset.sum_add_distrib, hneg, hcount] at hR2
  linarith

/-! ## 3. Pure-`Init` Binary-Trie Dual Accumulator (`IntTree`) & Soundness Theorem -/

/-- Binary trie of depth `d` storing integer dual-slack coefficients keyed by variable index. -/
inductive IntTree : Type
  | empty : IntTree
  | leaf (v : Int) : IntTree
  | node (l r : IntTree) : IntTree
  deriving Repr, DecidableEq

def IntTree.addAt : Nat → IntTree → Nat → Int → IntTree
  | 0, .leaf w, _, v => .leaf (w + v)
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, k, v =>
    if k.testBit d then .node l (r.addAt d k v) else .node (l.addAt d k v) r
  | d + 1, _, k, v =>
    if k.testBit d then .node .empty (IntTree.empty.addAt d k v)
    else .node (IntTree.empty.addAt d k v) .empty

def IntTree.allNonneg : IntTree → Bool
  | .empty => true
  | .leaf v => decide (0 ≤ v)
  | .node l r => l.allNonneg && r.allNonneg

noncomputable def IntTree.evalSum (ev : Nat → ℝ) : Nat → Nat → IntTree → ℝ
  | _, _, .empty => 0
  | _, base, .leaf v => (v : ℝ) * ev base
  | d + 1, base, .node l r =>
    l.evalSum ev d base + r.evalSum ev d (base + (1 <<< d))
  | 0, _, .node _ _ => 0

lemma IntTree.evalSum_nonneg {ev : Nat → ℝ} (hev : ∀ k, 0 ≤ ev k) :
    ∀ d base (t : IntTree), t.allNonneg = true → 0 ≤ t.evalSum ev d base
  | _, _, .empty, _ => by simp [IntTree.evalSum]
  | _, base, .leaf v, h => by
    simp only [IntTree.allNonneg, decide_eq_true_eq] at h
    simp only [IntTree.evalSum]
    exact mul_nonneg (by exact_mod_cast h) (hev base)
  | 0, _, .node _ _, _ => by simp [IntTree.evalSum]
  | d + 1, base, .node l r, h => by
    simp only [IntTree.allNonneg, Bool.and_eq_true] at h
    simp only [IntTree.evalSum]
    exact add_nonneg (IntTree.evalSum_nonneg hev d base l h.1) (IntTree.evalSum_nonneg hev d (base + (1 <<< d)) r h.2)

private lemma testBit_eq_bit (k d : Nat) (hk : k < 1 <<< (d + 1)) :
    (k.testBit d = true ∧ 1 <<< d ≤ k ∧ k - (1 <<< d) < 1 <<< d) ∨
    (k.testBit d = false ∧ k < 1 <<< d) := by
  have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
  have hsh1 : 1 <<< (d + 1) = 2 ^ (d + 1) := by simp [Nat.shiftLeft_eq]
  have htb : k.testBit d = decide ((k / 2 ^ d) % 2 = 1) := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  have hpos2d : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [hsh1, pow_succ] at hk
  have hdiv_lt : k / 2 ^ d < 2 := Nat.div_lt_of_lt_mul hk
  have hq_mod : (k / 2 ^ d) % 2 = k / 2 ^ d := Nat.mod_eq_of_lt hdiv_lt
  have hdm := Nat.div_add_mod k (2 ^ d)
  have hmod := Nat.mod_lt k hpos2d
  rw [hsh]
  cases ht : k.testBit d
  · right; refine ⟨rfl, ?_⟩
    rw [htb, hq_mod] at ht
    have hq0 : k / 2 ^ d = 0 := by
      have := of_decide_eq_false ht; omega
    rw [hq0, mul_zero, zero_add] at hdm; omega
  · left; refine ⟨rfl, ?_, ?_⟩
    · rw [htb, hq_mod] at ht
      have hq1 : k / 2 ^ d = 1 := by
        have := of_decide_eq_true ht; omega
      rw [hq1, mul_one] at hdm; omega
    · rw [htb, hq_mod] at ht
      have hq1 : k / 2 ^ d = 1 := by
        have := of_decide_eq_true ht; omega
      rw [hq1, mul_one] at hdm; omega

/-- Fold a list of `(key, val)` pairs into an `IntTree`. -/
def IntTree.addList (d : Nat) (t : IntTree) : List (Nat × Int) → IntTree
  | [] => t
  | (k, v) :: rest => IntTree.addList d (t.addAt d k v) rest

def IntTree.wf : Nat → IntTree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node l r => l.wf d ∧ r.wf d
  | _, _ => False

lemma IntTree.wf_empty (d : Nat) : IntTree.empty.wf d := by cases d <;> trivial

lemma IntTree.wf_addAt : ∀ d (t : IntTree) k v, t.wf d → (t.addAt d k v).wf d
  | 0, .leaf _, _, _, _ => trivial
  | 0, .empty, _, _, _ => trivial
  | 0, .node _ _, _, _, h => h.elim
  | d + 1, .empty, k, v, _ => by
    simp only [addAt]; split_ifs
    · exact ⟨wf_empty d, wf_addAt d .empty k v (wf_empty d)⟩
    · exact ⟨wf_addAt d .empty k v (wf_empty d), wf_empty d⟩
  | d + 1, .node l r, k, v, ⟨hl, hr⟩ => by
    simp only [addAt]; split_ifs
    · exact ⟨hl, wf_addAt d r k v hr⟩
    · exact ⟨wf_addAt d l k v hl, hr⟩
  | d + 1, .leaf _, _, _, h => h.elim

lemma IntTree.wf_addList (d : Nat) :
    ∀ (ps : List (Nat × Int)) (t : IntTree), t.wf d → (IntTree.addList d t ps).wf d
  | [], _, ht => ht
  | (k, v) :: rest, t, ht => wf_addList d rest (t.addAt d k v) (wf_addAt d t k v ht)

lemma IntTree.evalSum_addAt {ev : Nat → ℝ} :
    ∀ d base (t : IntTree) k v, t.wf d → k < 1 <<< d →
      (t.addAt d k v).evalSum ev d (base + 0) = t.evalSum ev d base + (v : ℝ) * ev (base + k)
  | 0, base, t, k, v, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; cases t <;> simp [addAt, evalSum]; ring
  | d + 1, base, t, k, v, hwf, hk => by
    have htb_cases := testBit_eq_bit k d hk
    have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by simp [Nat.shiftLeft_eq, pow_succ]; ring
    have hadd_mod : ∀ d' (t' : IntTree) k' v', (t'.addAt d' k' v') = (t'.addAt d' (k' % (1 <<< d')) v') := by
      intro d'; induction d' with
      | zero => intro t' _ _; cases t' <;> simp [addAt]
      | succ d' ih =>
        intro t' k' v'
        have hbit_eq : (k' % (1 <<< (d' + 1))).testBit d' = k'.testBit d' := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]; simp
        have hmod_eq : (k' % (1 <<< (d' + 1))) % (1 <<< d') = k' % (1 <<< d') := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, pow_succ]
          exact Nat.mod_mul_right_mod k' (2 ^ d') 2
        cases t' <;> simp only [addAt, hbit_eq] <;> split_ifs <;>
          congr 1 <;> rw [ih (k' := k'), ih (k' := k' % (1 <<< (d' + 1))), hmod_eq]
    rcases t with _ | w | ⟨l, r⟩
    · simp only [addAt, evalSum, add_zero]
      rcases htb_cases with ⟨ht, hge, hlt⟩ | ⟨ht, hlt⟩
      · simp only [ht, ↓reduceIte, evalSum, zero_add]
        rw [hadd_mod d .empty k v]
        have hk_mod : k % (1 <<< d) = k - (1 <<< d) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        rw [hk_mod]
        have hih := evalSum_addAt (ev := ev) d (base + (1 <<< d)) .empty (k - (1 <<< d)) v (wf_empty d) hlt
        simp only [evalSum, add_zero] at hih
        rw [hih, zero_add, show base + (1 <<< d) + (k - (1 <<< d)) = base + k by omega]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, evalSum, add_zero]
        have hih := evalSum_addAt (ev := ev) d base .empty k v (wf_empty d) hlt
        simp only [evalSum, add_zero] at hih
        rw [hih, zero_add]
    · exact hwf.elim
    · simp only [addAt, evalSum, add_zero]
      rcases htb_cases with ⟨ht, hge, hlt⟩ | ⟨ht, hlt⟩
      · simp only [ht, ↓reduceIte, evalSum]
        rw [hadd_mod d r k v]
        have hk_mod : k % (1 <<< d) = k - (1 <<< d) := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        rw [hk_mod]
        have hih := evalSum_addAt (ev := ev) d (base + (1 <<< d)) r (k - (1 <<< d)) v hwf.2 hlt
        simp only [add_zero] at hih
        rw [hih, show base + (1 <<< d) + (k - (1 <<< d)) = base + k by omega]; ring
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, evalSum]
        have hih := evalSum_addAt (ev := ev) d base l k v hwf.1 hlt
        simp only [add_zero] at hih
        rw [hih]; ring

lemma IntTree.evalSum_addList {ev : Nat → ℝ} (d : Nat) :
    ∀ (ps : List (Nat × Int)) (t : IntTree),
      t.wf d →
      (∀ p ∈ ps, p.1 < 1 <<< d) →
      (IntTree.addList d t ps).evalSum ev d 0 =
        t.evalSum ev d 0 + (ps.map (fun p => (p.2 : ℝ) * ev p.1)).sum
  | [], t, _, _ => by simp [addList]
  | (k, v) :: rest, t, hwf, hlt => by
    simp only [addList, List.map_cons, List.sum_cons]
    have h1 := evalSum_addList (ev := ev) d rest (t.addAt d k v) (wf_addAt d t k v hwf) (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
    have h2 := evalSum_addAt (ev := ev) d 0 t k v hwf (hlt (k, v) List.mem_cons_self)
    simp only [zero_add, add_zero] at h2
    linarith

/-- Tag for every constraint type in `build_exact_lp` (`exact_rational_dual.py`). -/
inductive CTag : Type
  | flowZOut (c r0 : Nat) : CTag
  | flowZIn  (c r1 : Nat) : CTag
  | flowWOut (c r0 r1 : Nat) : CTag
  | flowWIn  (c r1 r2 : Nat) : CTag
  | step     (c : Nat) : CTag
  | j2Res    (c s : Nat) : CTag
  | j3Res    (c s : Nat) : CTag
  | aggJ     (j c : Nat) : CTag
  | varUb    (k : Nat) : CTag
  deriving Repr

/-- Exact variable-index layout matching `exact_rational_dual.py`. -/
structure LPLayout where
  G : Nat
  M : Nat
  c0 : Nat
  half : Nat
  depth : Nat
  deriving Repr

def LPLayout.nEc (L : LPLayout) : Nat := L.half - L.c0
def LPLayout.nFc (L : LPLayout) : Nat := L.G - L.half
def LPLayout.offF (L : LPLayout) : Nat := L.nEc * L.M
def LPLayout.offZ (L : LPLayout) : Nat := L.offF + L.nFc * L.M
def LPLayout.offW (L : LPLayout) : Nat := L.offZ + L.nEc * L.M * L.M
def LPLayout.nv (L : LPLayout) : Nat := L.offW + L.nEc * L.M * L.M * L.M

def LPLayout.ie (L : LPLayout) (c r : Nat) : Nat := (c - L.c0) * L.M + r
def LPLayout.if_ (L : LPLayout) (c s : Nat) : Nat := L.offF + (c - L.half) * L.M + s
def LPLayout.iz (L : LPLayout) (c r0 r1 : Nat) : Nat := L.offZ + ((c - L.c0) * L.M + r0) * L.M + r1
def LPLayout.iw (L : LPLayout) (c r0 r1 r2 : Nat) : Nat := L.offW + (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2

noncomputable def LPLayout.evalVar (L : LPLayout) (N : Nat) (A : Finset Nat) (k : Nat) : ℝ :=
  if k < L.offF then
    (eVar L.G L.M N A (L.c0 + k / L.M) (k % L.M) : ℝ)
  else if k < L.offZ then
    let q := k - L.offF
    (fVar L.G L.M N A (L.half + q / L.M) (q % L.M) : ℝ)
  else if k < L.offW then
    let q := k - L.offZ
    let r1 := q % L.M
    let q1 := q / L.M
    (zVar L.G L.M N A (L.c0 + q1 / L.M) (q1 % L.M) r1 : ℝ)
  else if k < L.nv then
    let q := k - L.offW
    let r2 := q % L.M
    let q1 := q / L.M
    let r1 := q1 % L.M
    let q2 := q1 / L.M
    (wVar L.G L.M N A (L.c0 + q2 / L.M) (q2 % L.M) r1 r2 : ℝ)
  else 0

lemma LPLayout.evalVar_nonneg (L : LPLayout) (N : Nat) (A : Finset Nat) (k : Nat) :
    0 ≤ L.evalVar N A k := by
  unfold LPLayout.evalVar eVar fVar zVar wVar
  split_ifs <;> positivity

lemma LPLayout.evalVar_ie (L : LPLayout) (N : Nat) (A : Finset Nat) {c r : Nat}
    (hc1 : L.c0 ≤ c) (hc2 : c < L.half) (hr : r < L.M) :
    L.evalVar N A (L.ie c r) = (eVar L.G L.M N A c r : ℝ) := by
  have hM : 0 < L.M := by omega
  have hlt : L.ie c r < L.offF := by
    unfold LPLayout.ie LPLayout.offF LPLayout.nEc
    have : (c - L.c0) * L.M + r < (c - L.c0 + 1) * L.M := by rw [add_mul, one_mul]; omega
    have : (c - L.c0 + 1) * L.M ≤ (L.half - L.c0) * L.M := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [LPLayout.evalVar, if_pos hlt]
  unfold LPLayout.ie
  have hd : ((c - L.c0) * L.M + r) / L.M = c - L.c0 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr, zero_add]
  have hm : ((c - L.c0) * L.M + r) % L.M = r := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hd, hm, show L.c0 + (c - L.c0) = c by omega]

lemma LPLayout.evalVar_if (L : LPLayout) (N : Nat) (A : Finset Nat) {c s : Nat}
    (hc1 : L.half ≤ c) (hc2 : c < L.G) (hs : s < L.M) :
    L.evalVar N A (L.if_ c s) = (fVar L.G L.M N A c s : ℝ) := by
  have hM : 0 < L.M := by omega
  have hge : ¬ L.if_ c s < L.offF := by unfold LPLayout.if_; omega
  have hlt : L.if_ c s < L.offZ := by
    unfold LPLayout.if_ LPLayout.offZ LPLayout.nFc
    have : (c - L.half) * L.M + s < (c - L.half + 1) * L.M := by rw [add_mul, one_mul]; omega
    have : (c - L.half + 1) * L.M ≤ (L.G - L.half) * L.M := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [LPLayout.evalVar, if_neg hge, if_pos hlt]
  unfold LPLayout.if_; dsimp only
  have hq : L.offF + (c - L.half) * L.M + s - L.offF = (c - L.half) * L.M + s := by omega
  rw [hq, add_comm ((c - L.half) * L.M) s, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hs, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs, show L.half + (c - L.half) = c by omega]

lemma LPLayout.evalVar_iz (L : LPLayout) (N : Nat) (A : Finset Nat) {c r0 r1 : Nat}
    (hc1 : L.c0 ≤ c) (hc2 : c < L.half) (hr0 : r0 < L.M) (hr1 : r1 < L.M) :
    L.evalVar N A (L.iz c r0 r1) = (zVar L.G L.M N A c r0 r1 : ℝ) := by
  have hM : 0 < L.M := by omega
  have hge1 : ¬ L.iz c r0 r1 < L.offF := by unfold LPLayout.iz LPLayout.offZ; omega
  have hge2 : ¬ L.iz c r0 r1 < L.offZ := by unfold LPLayout.iz; omega
  have hlt : L.iz c r0 r1 < L.offW := by
    unfold LPLayout.iz LPLayout.offW LPLayout.nEc
    have : (c - L.c0) * L.M + r0 < (L.half - L.c0) * L.M := by
      have : (c - L.c0) * L.M + r0 < (c - L.c0 + 1) * L.M := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
    have : ((c - L.c0) * L.M + r0) * L.M + r1 < ((c - L.c0) * L.M + r0 + 1) * L.M := by nlinarith
    have : ((c - L.c0) * L.M + r0 + 1) * L.M ≤ (L.half - L.c0) * L.M * L.M := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [LPLayout.evalVar, if_neg hge1, if_neg hge2, if_pos hlt]
  unfold LPLayout.iz; dsimp only
  have hq : L.offZ + ((c - L.c0) * L.M + r0) * L.M + r1 - L.offZ = ((c - L.c0) * L.M + r0) * L.M + r1 := by omega
  rw [hq, add_comm (((c - L.c0) * L.M + r0) * L.M) r1,
      Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr1, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1,
      add_comm ((c - L.c0) * L.M) r0,
      Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr0, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0,
      show L.c0 + (c - L.c0) = c by omega]

lemma LPLayout.evalVar_iw (L : LPLayout) (N : Nat) (A : Finset Nat) {c r0 r1 r2 : Nat}
    (hc1 : L.c0 ≤ c) (hc2 : c < L.half) (hr0 : r0 < L.M) (hr1 : r1 < L.M) (hr2 : r2 < L.M) :
    L.evalVar N A (L.iw c r0 r1 r2) = (wVar L.G L.M N A c r0 r1 r2 : ℝ) := by
  have hM : 0 < L.M := by omega
  have hge1 : ¬ L.iw c r0 r1 r2 < L.offF := by unfold LPLayout.iw LPLayout.offW LPLayout.offZ; omega
  have hge2 : ¬ L.iw c r0 r1 r2 < L.offZ := by unfold LPLayout.iw LPLayout.offW; omega
  have hge3 : ¬ L.iw c r0 r1 r2 < L.offW := by unfold LPLayout.iw; omega
  have hlt : L.iw c r0 r1 r2 < L.nv := by
    unfold LPLayout.iw LPLayout.nv LPLayout.nEc
    have h1 : (c - L.c0) * L.M + r0 < (L.half - L.c0) * L.M := by
      have : (c - L.c0) * L.M + r0 < (c - L.c0 + 1) * L.M := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
    have h2 : ((c - L.c0) * L.M + r0) * L.M + r1 < (L.half - L.c0) * L.M * L.M := by
      have : ((c - L.c0) * L.M + r0) * L.M + r1 < ((c - L.c0) * L.M + r0 + 1) * L.M := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
    have h3 : (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 < (L.half - L.c0) * L.M * L.M * L.M := by
      have : (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 < (((c - L.c0) * L.M + r0) * L.M + r1 + 1) * L.M := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
    omega
  rw [LPLayout.evalVar, if_neg hge1, if_neg hge2, if_neg hge3, if_pos hlt]
  unfold LPLayout.iw; dsimp only
  have hq : L.offW + (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 - L.offW =
      (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 := by omega
  rw [hq, add_comm ((((c - L.c0) * L.M + r0) * L.M + r1) * L.M) r2,
      Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr2, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2,
      add_comm (((c - L.c0) * L.M + r0) * L.M) r1,
      Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr1, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1,
      add_comm ((c - L.c0) * L.M) r0,
      Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr0, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0,
      show L.c0 + (c - L.c0) = c by omega]

lemma LPLayout.evalVar_ub_real_le (L : LPLayout) {N : Nat} {A : Finset Nat}
    (hG : 0 < L.G) (hM : 0 < L.M) (k : Nat) :
    L.evalVar N A k ≤ (N : ℝ) / ((L.G * L.M : Nat) : ℝ) + 2 := by
  have hE : ∀ c r, (eVar L.G L.M N A c r : ℝ) ≤ (N : ℝ) / ((L.G * L.M : Nat) : ℝ) + 2 := fun c r => by
    have h1 : ((Finset.Ioc (cellPt L.G N c) (cellPt L.G N (c + 1)) ∩ A).filter (fun x => x % L.M = r)).card ≤
        (cellPt L.G N (c + 1) - cellPt L.G N c) / L.M + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (res_card_Ioc_le hM)
    have hR : (eVar L.G L.M N A c r : ℝ) ≤ (((cellPt L.G N (c + 1) - cellPt L.G N c) / L.M + 1 : Nat) : ℝ) := by
      unfold eVar; push_cast; exact_mod_cast h1
    exact hR.trans (cell_width_divM_real_le hG hM)
  have hF : ∀ c s, (fVar L.G L.M N A c s : ℝ) ≤ (N : ℝ) / ((L.G * L.M : Nat) : ℝ) + 2 := fun c s => by
    have h1 : ((Finset.Ioc (cellPt L.G N c) (cellPt L.G N (c + 1)) \ A).filter (fun x => x % L.M = s)).card ≤
        (cellPt L.G N (c + 1) - cellPt L.G N c) / L.M + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (res_card_Ioc_le hM)
    have hR : (fVar L.G L.M N A c s : ℝ) ≤ (((cellPt L.G N (c + 1) - cellPt L.G N c) / L.M + 1 : Nat) : ℝ) := by
      unfold fVar; push_cast; exact_mod_cast h1
    exact hR.trans (cell_width_divM_real_le hG hM)
  have hZ : ∀ c r0 r1, (zVar L.G L.M N A c r0 r1 : ℝ) ≤ (N : ℝ) / ((L.G * L.M : Nat) : ℝ) + 2 := fun c r0 r1 => by
    by_cases hr1 : r1 < L.M
    · have hle : (zVar L.G L.M N A c r0 r1 : ℝ) ≤ ∑ x ∈ Finset.range L.M, (zVar L.G L.M N A c r0 x : ℝ) :=
        Finset.single_le_sum (f := fun x => (zVar L.G L.M N A c r0 x : ℝ))
          (fun x _ => by unfold zVar; positivity) (Finset.mem_range.mpr hr1)
      have hb : ∑ x ∈ Finset.range L.M, (zVar L.G L.M N A c r0 x : ℝ) ≤ (eVar L.G L.M N A c r0 : ℝ) := by
        exact_mod_cast (z_out_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r0 := r0) (A := A) hM).2
      exact (hle.trans hb).trans (hE c r0)
    · have hz0 : zNat L.G L.M N A c r0 r1 = 0 := by
        unfold zNat; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨h1, _, hm⟩; have := Nat.mod_lt (((Finset.Ioc (cellPt L.G N c) (cellPt L.G N (c + 1)) ∩ A).orderEmbOfFin rfl) ⟨i + 1, h1⟩) hM; omega
      unfold zVar; rw [hz0]; simp; positivity
  have hW : ∀ c r0 r1 r2, (wVar L.G L.M N A c r0 r1 r2 : ℝ) ≤ (N : ℝ) / ((L.G * L.M : Nat) : ℝ) + 2 := fun c r0 r1 r2 => by
    by_cases hr2 : r2 < L.M
    · have hle : (wVar L.G L.M N A c r0 r1 r2 : ℝ) ≤ ∑ x ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 x : ℝ) :=
        Finset.single_le_sum (f := fun x => (wVar L.G L.M N A c r0 r1 x : ℝ))
          (fun x _ => by unfold wVar; positivity) (Finset.mem_range.mpr hr2)
      have hb : ∑ x ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 x : ℝ) ≤ (zVar L.G L.M N A c r0 r1 : ℝ) := by
        exact_mod_cast (w_out_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r0 := r0) (r1 := r1) (A := A) hM).2
      exact (hle.trans hb).trans (hZ c r0 r1)
    · have hw0 : wNat L.G L.M N A c r0 r1 r2 = 0 := by
        unfold wNat; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨h2, _, _, hm⟩; have := Nat.mod_lt (((Finset.Ioc (cellPt L.G N c) (cellPt L.G N (c + 1)) ∩ A).orderEmbOfFin rfl) ⟨i + 2, h2⟩) hM; omega
      unfold wVar; rw [hw0]; simp; positivity
  unfold LPLayout.evalVar
  split_ifs
  · exact hE _ _
  · exact hF _ _
  · exact hZ _ _ _
  · exact hW _ _ _ _
  · positivity

/-- Target cell contribution list for `j = 2, 3`. -/
def targetCellTerms (L : LPLayout) (lo j s : Nat) : List (Nat × Int) :=
  (List.range j).filterMap fun dt =>
    let t := lo + dt
    if t < L.half then if L.c0 ≤ t then some (L.ie t s, 1) else none
    else some (L.if_ t s, -1)

def aggTargetTerms (L : LPLayout) (lo j : Nat) : List (Nat × Int) :=
  (List.range j).flatMap fun dt =>
    let t := lo + dt
    if t < L.half then
      if L.c0 ≤ t then (List.range L.M).map (fun r => (L.ie t r, 1)) else []
    else (List.range L.M).map (fun s => (L.if_ t s, -1))

def rowTerms (L : LPLayout) : CTag → List (Nat × Int)
  | .flowZOut c r0 => (L.ie c r0, -1) :: (List.range L.M).map (fun r1 => (L.iz c r0 r1, 1))
  | .flowZIn c r1 => (L.ie c r1, -1) :: (List.range L.M).map (fun r0 => (L.iz c r0 r1, 1))
  | .flowWOut c r0 r1 => (L.iz c r0 r1, -1) :: (List.range L.M).map (fun r2 => (L.iw c r0 r1 r2, 1))
  | .flowWIn c r1 r2 => (L.iz c r1 r2, -1) :: (List.range L.M).map (fun r0 => (L.iw c r0 r1 r2, 1))
  | .step c => (List.range L.M).flatMap (fun r0 => (List.range L.M).map (fun r1 => (L.iz c r0 r1, (minStep r0 r1 L.M : Int))))
  | .j2Res c s => (List.range L.M).map (fun r0 => (L.iz c r0 ((s + L.M - r0) % L.M), 1)) ++ targetCellTerms L (2 * c) 2 s
  | .j3Res c s => (List.range L.M).flatMap (fun r0 => (List.range L.M).map (fun r1 => (L.iw c r0 r1 ((s + 2 * L.M - r0 - r1) % L.M), 1))) ++ targetCellTerms L (3 * c) 3 s
  | .aggJ j c => (List.range L.M).map (fun r => (L.ie c r, 1)) ++ aggTargetTerms L (j * c) j
  | .varUb k => [(k, 1)]

def countLow (L : LPLayout) (lo j : Nat) : Nat :=
  ((List.range j).filter (fun dt => decide (lo + dt < L.half))).length

/-- Scaled RHS main coefficient (multiplied by `N / (G * M)`). -/
def rowRhsMain (L : LPLayout) : CTag → Nat
  | .flowZOut _ _ => 0
  | .flowZIn _ _ => 0
  | .flowWOut _ _ _ => 0
  | .flowWIn _ _ _ => 0
  | .step _ => L.M
  | .j2Res c _ => countLow L (2 * c) 2
  | .j3Res c _ => countLow L (3 * c) 3
  | .aggJ j c => countLow L (j * c) j * L.M
  | .varUb _ => 1

/-- Constant `O(1)` boundary-error allowance per unit weight. -/
def rowRhsErr (L : LPLayout) : CTag → Nat
  | .flowZOut _ _ => 1
  | .flowZIn _ _ => 1
  | .flowWOut _ _ _ => 1
  | .flowWIn _ _ _ => 1
  | .step _ => 1
  | .j2Res c _ => 2 * countLow L (2 * c) 2
  | .j3Res c _ => 2 * countLow L (3 * c) 3
  | .aggJ j c => countLow L (j * c) j + (j - 1)
  | .varUb _ => 2

def validTag (L : LPLayout) : CTag → Bool
  | .flowZOut c r0 => decide (L.c0 ≤ c ∧ c < L.half ∧ r0 < L.M)
  | .flowZIn c r1 => decide (L.c0 ≤ c ∧ c < L.half ∧ r1 < L.M)
  | .flowWOut c r0 r1 => decide (L.c0 ≤ c ∧ c < L.half ∧ r0 < L.M ∧ r1 < L.M)
  | .flowWIn c r1 r2 => decide (L.c0 ≤ c ∧ c < L.half ∧ r1 < L.M ∧ r2 < L.M)
  | .step c => decide (L.c0 ≤ c ∧ c < L.half)
  | .j2Res c s => decide (L.c0 ≤ c ∧ c < L.half ∧ s < L.M ∧ 2 * (c + 1) ≤ L.G)
  | .j3Res c s => decide (L.c0 ≤ c ∧ c < L.half ∧ s < L.M ∧ 3 * (c + 1) ≤ L.G)
  | .aggJ j c => decide (2 ≤ j ∧ L.c0 ≤ c ∧ c < L.half ∧ j * (c + 1) ≤ L.G)
  | .varUb k => decide (k < L.nv)

def isFlowTag : CTag → Bool
  | .flowZOut _ _ | .flowZIn _ _ | .flowWOut _ _ _ | .flowWIn _ _ _ => true
  | _ => false

def scaledContribs (L : LPLayout) (rows : List (CTag × Int)) : List (Nat × Int) :=
  rows.flatMap fun (tag, y) => (rowTerms L tag).map (fun (k, a) => (k, y * a))

def objNegTerms (L : LPLayout) (D : Nat) : List (Nat × Int) :=
  ((List.range L.nEc).flatMap fun dc => (List.range L.M).map fun r => (L.ie (L.c0 + dc) r, -(D : Int))) ++
  ((List.range L.nFc).flatMap fun dc => (List.range L.M).map fun s => (L.if_ (L.half + dc) s, (D : Int)))

def certRhsMain (L : LPLayout) (rows : List (CTag × Int)) : Nat :=
  (rows.map fun (tag, y) => if isFlowTag tag then 0 else y.toNat * rowRhsMain L tag).sum

def certRhsErr (L : LPLayout) (rows : List (CTag × Int)) : Nat :=
  (rows.map fun (tag, y) =>
    if isFlowTag tag then (if y < 0 then y.natAbs else 0)
    else y.toNat * rowRhsErr L tag).sum

lemma certRhsMain_append (L : LPLayout) (a b : List (CTag × Int)) :
    certRhsMain L (a ++ b) = certRhsMain L a + certRhsMain L b := by
  unfold certRhsMain; rw [List.map_append, List.sum_append]

lemma certRhsErr_append (L : LPLayout) (a b : List (CTag × Int)) :
    certRhsErr L (a ++ b) = certRhsErr L a + certRhsErr L b := by
  unfold certRhsErr; rw [List.map_append, List.sum_append]

def checkDualCert (L : LPLayout) (D numB denB cErr : Nat) (rows : List (CTag × Int)) : Bool :=
  decide (0 < L.G ∧ 0 < L.M ∧ 2 * L.half = L.G ∧ L.c0 ≤ L.half ∧ 0 < D ∧ 0 < denB ∧ L.nv ≤ 1 <<< L.depth) &&
  rows.all (fun (tag, y) => validTag L tag && (isFlowTag tag || decide (0 ≤ y))) &&
  let t := IntTree.addList L.depth (IntTree.addList L.depth .empty (objNegTerms L D)) (scaledContribs L rows)
  t.allNonneg &&
  decide (D * denB * L.G * L.M + 2 * denB * certRhsMain L rows ≤ 2 * numB * D * L.G * L.M) &&
  decide (D + certRhsErr L rows ≤ D * cErr)

private lemma eval_list_map_range {ev : Nat → ℝ} {M : Nat} (g : Nat → Nat) (coef : Nat → Int) :
    (((List.range M).map (fun r => (g r, coef r))).map (fun p => (p.2 : ℝ) * ev p.1)).sum =
      ∑ r ∈ Finset.range M, (coef r : ℝ) * ev (g r) := by
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
  have hts : (List.range M).toFinset = Finset.range M := by ext x; simp
  rw [hts]
  rfl

private lemma countLow_eq_card (L : LPLayout) (lo j : Nat) :
    countLow L lo j = ((Finset.range j).filter (fun dt => lo + dt < L.half)).card := by
  unfold countLow
  have hnd : ((List.range j).filter (fun dt => decide (lo + dt < L.half))).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp [List.mem_toFinset]

private lemma eval_targetCellTerms (L : LPLayout) (N : Nat) (A : Finset Nat) {lo j s : Nat}
    (hhi : lo + j ≤ L.G) (hs : s < L.M) :
    ((targetCellTerms L lo j s).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      ∑ dt ∈ Finset.range j,
        if lo + dt < L.half then (if L.c0 ≤ lo + dt then (eVar L.G L.M N A (lo + dt) s : ℝ) else 0)
        else -(fVar L.G L.M N A (lo + dt) s : ℝ) := by
  unfold targetCellTerms
  have haux : ∀ (xs : List Nat), (∀ dt ∈ xs, lo + dt < L.G) →
      ((xs.filterMap fun dt =>
          let t := lo + dt
          if t < L.half then if L.c0 ≤ t then some (L.ie t s, (1 : Int)) else none
          else some (L.if_ t s, (-1 : Int))).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      (xs.map fun dt =>
          if lo + dt < L.half then (if L.c0 ≤ lo + dt then (eVar L.G L.M N A (lo + dt) s : ℝ) else 0)
          else -(fVar L.G L.M N A (lo + dt) s : ℝ)).sum := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons dt rest ih =>
      intro hlt
      have hdt := hlt dt List.mem_cons_self
      have hih := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      split_ifs with h1 h2
      · simp only [List.map_cons, List.sum_cons, Int.cast_one, one_mul, hih,
                   L.evalVar_ie N A h2 h1 hs]
      · simp only [hih, zero_add]
      · simp only [List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_one, neg_one_mul, hih,
                   L.evalVar_if N A (by omega) hdt hs]
  rw [haux (List.range j) (fun dt hdt => by have := List.mem_range.mp hdt; omega)]
  rw [← List.sum_toFinset _ List.nodup_range]
  have hts : (List.range j).toFinset = Finset.range j := by ext x; simp
  rw [hts]

private lemma eval_aggTargetTerms (L : LPLayout) (N : Nat) (A : Finset Nat) {lo j : Nat}
    (hhi : lo + j ≤ L.G) :
    ((aggTargetTerms L lo j).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      ∑ dt ∈ Finset.range j,
        if lo + dt < L.half then
          (if L.c0 ≤ lo + dt then ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (lo + dt) r : ℝ) else 0)
        else -(∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (lo + dt) s : ℝ)) := by
  unfold aggTargetTerms
  have haux : ∀ (xs : List Nat), (∀ dt ∈ xs, lo + dt < L.G) →
      ((xs.flatMap fun dt =>
          let t := lo + dt
          if t < L.half then
            if L.c0 ≤ t then (List.range L.M).map (fun r => (L.ie t r, (1 : Int))) else []
          else (List.range L.M).map (fun s => (L.if_ t s, (-1 : Int)))).map
        (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      (xs.map fun dt =>
          if lo + dt < L.half then
            (if L.c0 ≤ lo + dt then ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (lo + dt) r : ℝ) else 0)
          else -(∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (lo + dt) s : ℝ))).sum := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons dt rest ih =>
      intro hlt
      have hdt := hlt dt List.mem_cons_self
      have hih := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hih]
      congr 1
      split_ifs with h1 h2
      · rw [eval_list_map_range (ev := L.evalVar N A) (fun r => L.ie (lo + dt) r) (fun _ => 1)]
        refine Finset.sum_congr rfl fun r hr => by
          rw [Int.cast_one, one_mul, L.evalVar_ie N A h2 h1 (Finset.mem_range.mp hr)]
      · simp
      · rw [eval_list_map_range (ev := L.evalVar N A) (fun s => L.if_ (lo + dt) s) (fun _ => -1)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs => by
          rw [Int.cast_neg, Int.cast_one, neg_one_mul, L.evalVar_if N A (by omega) hdt (Finset.mem_range.mp hs)]
  rw [haux (List.range j) (fun dt hdt => by have := List.mem_range.mp hdt; omega)]
  rw [← List.sum_toFinset _ List.nodup_range]
  have hts : (List.range j).toFinset = Finset.range j := by ext x; simp
  rw [hts]

private lemma ie_lt_nv (L : LPLayout) {c r : Nat} (hc1 : L.c0 ≤ c) (hc2 : c < L.half) (hr : r < L.M) :
    L.ie c r < L.nv := by
  unfold LPLayout.ie LPLayout.nv LPLayout.offW LPLayout.offZ LPLayout.offF LPLayout.nEc
  have : (c - L.c0) * L.M + r < (c - L.c0 + 1) * L.M := by rw [add_mul, one_mul]; omega
  have : (c - L.c0 + 1) * L.M ≤ (L.half - L.c0) * L.M := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma if_lt_nv (L : LPLayout) {c s : Nat} (hc1 : L.half ≤ c) (hc2 : c < L.G) (hs : s < L.M) :
    L.if_ c s < L.nv := by
  unfold LPLayout.if_ LPLayout.nv LPLayout.offW LPLayout.offZ LPLayout.nFc
  have : (c - L.half) * L.M + s < (c - L.half + 1) * L.M := by rw [add_mul, one_mul]; omega
  have : (c - L.half + 1) * L.M ≤ (L.G - L.half) * L.M := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma iz_lt_nv (L : LPLayout) {c r0 r1 : Nat} (hc1 : L.c0 ≤ c) (hc2 : c < L.half)
    (hr0 : r0 < L.M) (hr1 : r1 < L.M) : L.iz c r0 r1 < L.nv := by
  unfold LPLayout.iz LPLayout.nv LPLayout.offW LPLayout.nEc
  have h1 : (c - L.c0) * L.M + r0 < (L.half - L.c0) * L.M := by
    have : (c - L.c0) * L.M + r0 < (c - L.c0 + 1) * L.M := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  have h2 : ((c - L.c0) * L.M + r0) * L.M + r1 < (L.half - L.c0) * L.M * L.M := by
    have : ((c - L.c0) * L.M + r0) * L.M + r1 < ((c - L.c0) * L.M + r0 + 1) * L.M := by nlinarith
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  omega

private lemma iw_lt_nv (L : LPLayout) {c r0 r1 r2 : Nat} (hc1 : L.c0 ≤ c) (hc2 : c < L.half)
    (hr0 : r0 < L.M) (hr1 : r1 < L.M) (hr2 : r2 < L.M) : L.iw c r0 r1 r2 < L.nv := by
  unfold LPLayout.iw LPLayout.nv LPLayout.nEc
  have h1 : (c - L.c0) * L.M + r0 < (L.half - L.c0) * L.M := by
    have : (c - L.c0) * L.M + r0 < (c - L.c0 + 1) * L.M := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  have h2 : ((c - L.c0) * L.M + r0) * L.M + r1 < (L.half - L.c0) * L.M * L.M := by
    have : ((c - L.c0) * L.M + r0) * L.M + r1 < ((c - L.c0) * L.M + r0 + 1) * L.M := by nlinarith
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  have h3 : (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 < (L.half - L.c0) * L.M * L.M * L.M := by
    have : (((c - L.c0) * L.M + r0) * L.M + r1) * L.M + r2 < (((c - L.c0) * L.M + r0) * L.M + r1 + 1) * L.M := by nlinarith
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  omega

private lemma objNegTerms_lt_nv (L : LPLayout) (D : Nat) :
    ∀ p ∈ objNegTerms L D, p.1 < L.nv := by
  intro p hp
  unfold objNegTerms at hp
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨dc, hdc, r, hr, rfl⟩ | ⟨dc, hdc, s, hs, rfl⟩
  · exact ie_lt_nv L (by omega) (by unfold LPLayout.nEc at hdc; omega) hr
  · exact if_lt_nv L (by omega) (by unfold LPLayout.nFc at hdc; omega) hs

private lemma rowTerms_lt_nv (L : LPLayout) (hM : 0 < L.M) (tag : CTag) (hv : validTag L tag = true) :
    ∀ p ∈ rowTerms L tag, p.1 < L.nv := by
  intro p hp
  cases tag with
  | flowZOut c r0 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨r1, hr1, rfl⟩
    · exact ie_lt_nv L hv.1 hv.2.1 hv.2.2
    · exact iz_lt_nv L hv.1 hv.2.1 hv.2.2 hr1
  | flowZIn c r1 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨r0, hr0, rfl⟩
    · exact ie_lt_nv L hv.1 hv.2.1 hv.2.2
    · exact iz_lt_nv L hv.1 hv.2.1 hr0 hv.2.2
  | flowWOut c r0 r1 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨r2, hr2, rfl⟩
    · exact iz_lt_nv L hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    · exact iw_lt_nv L hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hr2
  | flowWIn c r1 r2 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨r0, hr0, rfl⟩
    · exact iz_lt_nv L hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    · exact iw_lt_nv L hv.1 hv.2.1 hr0 hv.2.2.1 hv.2.2.2
  | step c =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨r0, hr0, r1, hr1, rfl⟩
    exact iz_lt_nv L hv.1 hv.2 hr0 hr1
  | j2Res c s =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, targetCellTerms, List.mem_append, List.mem_map, List.mem_range, List.mem_filterMap] at hp
    rcases hp with ⟨r0, hr0, rfl⟩ | ⟨dt, hdt, hfm⟩
    · exact iz_lt_nv L hv.1 hv.2.1 hr0 (Nat.mod_lt _ hM)
    · split_ifs at hfm with h1 h2
      · have hp' : (L.ie (2 * c + dt) s, (1 : Int)) = p := Option.some.inj hfm
        rw [← hp']; exact ie_lt_nv L h2 h1 hv.2.2.1
      · have hp' : (L.if_ (2 * c + dt) s, (-1 : Int)) = p := Option.some.inj hfm
        rw [← hp']; exact if_lt_nv L (by omega) (by omega) hv.2.2.1
  | j3Res c s =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, targetCellTerms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filterMap] at hp
    rcases hp with ⟨r0, hr0, r1, hr1, rfl⟩ | ⟨dt, hdt, hfm⟩
    · exact iw_lt_nv L hv.1 hv.2.1 hr0 hr1 (Nat.mod_lt _ hM)
    · split_ifs at hfm with h1 h2
      · have hp' : (L.ie (3 * c + dt) s, (1 : Int)) = p := Option.some.inj hfm
        rw [← hp']; exact ie_lt_nv L h2 h1 hv.2.2.1
      · have hp' : (L.if_ (3 * c + dt) s, (-1 : Int)) = p := Option.some.inj hfm
        rw [← hp']; exact if_lt_nv L (by omega) (by omega) hv.2.2.1
  | aggJ j c =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, aggTargetTerms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨r, hr, rfl⟩ | ⟨dt, hdt, hmem⟩
    · exact ie_lt_nv L hv.2.1 hv.2.2.1 hr
    · have hmul : j * c + j = j * (c + 1) := by ring
      split_ifs at hmem with h1 h2
      · simp only [List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨r, hr, rfl⟩; exact ie_lt_nv L h2 h1 hr
      · simp at hmem
      · simp only [List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨s, hs, rfl⟩; exact if_lt_nv L (by omega) (by omega) hs
  | varUb k =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [rowTerms, List.mem_singleton] at hp
    subst hp; exact hv

private lemma eval_scaledContribs_eq (L : LPLayout) (N : Nat) (A : Finset Nat) (rows : List (CTag × Int)) :
    ((scaledContribs L rows).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      (rows.map (fun (tag, y) => (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)).sum := by
  induction rows with
  | nil => simp [scaledContribs]
  | cons hd rest ih =>
    rcases hd with ⟨tag, y⟩
    unfold scaledContribs at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rw [List.map_map]
    have hmul : ∀ (ps : List (Nat × Int)),
        (ps.map (fun p => ((y * p.2 : Int) : ℝ) * L.evalVar N A p.1)).sum =
          (y : ℝ) * (ps.map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum := fun ps => by
      induction ps with
      | nil => simp
      | cons p ps' ihp =>
        simp only [List.map_cons, List.sum_cons, Int.cast_mul]
        have ihp' : (List.map (fun p => (y : ℝ) * (p.2 : ℝ) * L.evalVar N A p.1) ps').sum =
            (y : ℝ) * (List.map (fun p => (p.2 : ℝ) * L.evalVar N A p.1) ps').sum := by
          simpa only [Int.cast_mul] using ihp
        rw [ihp']; ring
    exact hmul (rowTerms L tag)

private lemma eval_row_contrib_le (L : LPLayout) {N : Nat} {A : Finset Nat}
    (hG : 0 < L.G) (hM : 0 < L.M) (hcsf : ConsecutiveSumFree A)
    (tag : CTag) (y : Int)
    (hv : validTag L tag = true) (hy : isFlowTag tag = true ∨ 0 ≤ y) :
    (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum ≤
      ((if isFlowTag tag then 0 else y.toNat * rowRhsMain L tag : Nat) : ℝ) *
        ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) +
      ((if isFlowTag tag then (if y < 0 then y.natAbs else 0) else y.toNat * rowRhsErr L tag : Nat) : ℝ) := by
  have hflow_bound : ∀ v : ℝ, -1 ≤ v → v ≤ 0 →
      (y : ℝ) * v ≤ ((if y < 0 then y.natAbs else 0 : Nat) : ℝ) := fun v hlo hhi => by
    split_ifs with hneg
    · have habs : (y.natAbs : ℝ) = -(y : ℝ) := by
        have hI : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0)
        have hR : ((y.natAbs : Int) : ℝ) = ((-y : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) hI
        simpa only [Int.cast_natCast, Int.cast_neg] using hR
      rw [habs]; nlinarith
    · have hy0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 0 ≤ y by omega)
      nlinarith
  have hpos_bound : ∀ (v : ℝ) (m e : Nat), 0 ≤ y →
      v ≤ (m : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + (e : ℝ) →
      (y : ℝ) * v ≤ ((y.toNat * m : Nat) : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + ((y.toNat * e : Nat) : ℝ) :=
    fun v m e hy0 hle => by
      have hyR : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hy0)
      rw [Nat.cast_mul y.toNat m, Nat.cast_mul y.toNat e, hyR]
      have : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
      nlinarith
  have hGM_eq : (N : ℝ) / (L.G : ℝ) = (L.M : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) := by
    have hGR : (0 : ℝ) < (L.G : ℝ) := by exact_mod_cast hG
    have hMR : (0 : ℝ) < (L.M : ℝ) := by exact_mod_cast hM
    push_cast; field_simp [ne_of_gt hGR, ne_of_gt hMR]
  cases tag with
  | flowZOut c r0 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
    have hsum : ((rowTerms L (.flowZOut c r0)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r1 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ)) - (eVar L.G L.M N A c r0 : ℝ) := by
      simp only [rowTerms, List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_one, neg_one_mul,
                 L.evalVar_ie N A hv.1 hv.2.1 hv.2.2]
      rw [eval_list_map_range (ev := L.evalVar N A) (fun r1 => L.iz c r0 r1) (fun _ => 1)]
      have : ∑ r1 ∈ Finset.range L.M, ((1 : Int) : ℝ) * L.evalVar N A (L.iz c r0 r1) =
          ∑ r1 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) :=
        Finset.sum_congr rfl fun r1 hr1 => by
          rw [Int.cast_one, one_mul, L.evalVar_iz N A hv.1 hv.2.1 hv.2.2 (Finset.mem_range.mp hr1)]
      linarith
    rw [hsum]
    have hb := z_out_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r0 := r0) (A := A) hM
    have h1 : (eVar L.G L.M N A c r0 : ℝ) - 1 ≤ ∑ r1 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) := by
      exact_mod_cast hb.1
    have h2 : ∑ r1 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) ≤ (eVar L.G L.M N A c r0 : ℝ) := by
      exact_mod_cast hb.2
    exact hflow_bound _ (by linarith) (by linarith)
  | flowZIn c r1 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
    have hsum : ((rowTerms L (.flowZIn c r1)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r0 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ)) - (eVar L.G L.M N A c r1 : ℝ) := by
      simp only [rowTerms, List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_one, neg_one_mul,
                 L.evalVar_ie N A hv.1 hv.2.1 hv.2.2]
      rw [eval_list_map_range (ev := L.evalVar N A) (fun r0 => L.iz c r0 r1) (fun _ => 1)]
      have : ∑ r0 ∈ Finset.range L.M, ((1 : Int) : ℝ) * L.evalVar N A (L.iz c r0 r1) =
          ∑ r0 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) :=
        Finset.sum_congr rfl fun r0 hr0 => by
          rw [Int.cast_one, one_mul, L.evalVar_iz N A hv.1 hv.2.1 (Finset.mem_range.mp hr0) hv.2.2]
      linarith
    rw [hsum]
    have hb := z_in_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r1 := r1) (A := A) hM
    have h1 : (eVar L.G L.M N A c r1 : ℝ) - 1 ≤ ∑ r0 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) := by
      exact_mod_cast hb.1
    have h2 : ∑ r0 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 r1 : ℝ) ≤ (eVar L.G L.M N A c r1 : ℝ) := by
      exact_mod_cast hb.2
    exact hflow_bound _ (by linarith) (by linarith)
  | flowWOut c r0 r1 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
    have hsum : ((rowTerms L (.flowWOut c r0 r1)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r2 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ)) - (zVar L.G L.M N A c r0 r1 : ℝ) := by
      simp only [rowTerms, List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_one, neg_one_mul,
                 L.evalVar_iz N A hv.1 hv.2.1 hv.2.2.1 hv.2.2.2]
      rw [eval_list_map_range (ev := L.evalVar N A) (fun r2 => L.iw c r0 r1 r2) (fun _ => 1)]
      have : ∑ r2 ∈ Finset.range L.M, ((1 : Int) : ℝ) * L.evalVar N A (L.iw c r0 r1 r2) =
          ∑ r2 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) :=
        Finset.sum_congr rfl fun r2 hr2 => by
          rw [Int.cast_one, one_mul, L.evalVar_iw N A hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 (Finset.mem_range.mp hr2)]
      linarith
    rw [hsum]
    have hb := w_out_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r0 := r0) (r1 := r1) (A := A) hM
    have h1 : (zVar L.G L.M N A c r0 r1 : ℝ) - 1 ≤ ∑ r2 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) := by
      exact_mod_cast hb.1
    have h2 : ∑ r2 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) ≤ (zVar L.G L.M N A c r0 r1 : ℝ) := by
      exact_mod_cast hb.2
    exact hflow_bound _ (by linarith) (by linarith)
  | flowWIn c r1 r2 =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
    have hsum : ((rowTerms L (.flowWIn c r1 r2)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r0 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ)) - (zVar L.G L.M N A c r1 r2 : ℝ) := by
      simp only [rowTerms, List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_one, neg_one_mul,
                 L.evalVar_iz N A hv.1 hv.2.1 hv.2.2.1 hv.2.2.2]
      rw [eval_list_map_range (ev := L.evalVar N A) (fun r0 => L.iw c r0 r1 r2) (fun _ => 1)]
      have : ∑ r0 ∈ Finset.range L.M, ((1 : Int) : ℝ) * L.evalVar N A (L.iw c r0 r1 r2) =
          ∑ r0 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) :=
        Finset.sum_congr rfl fun r0 hr0 => by
          rw [Int.cast_one, one_mul, L.evalVar_iw N A hv.1 hv.2.1 (Finset.mem_range.mp hr0) hv.2.2.1 hv.2.2.2]
      linarith
    rw [hsum]
    have hb := w_in_bounds (G := L.G) (M := L.M) (N := N) (c := c) (r1 := r1) (r2 := r2) (A := A) hM
    have h1 : (zVar L.G L.M N A c r1 r2 : ℝ) - 1 ≤ ∑ r0 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) := by
      exact_mod_cast hb.1
    have h2 : ∑ r0 ∈ Finset.range L.M, (wVar L.G L.M N A c r0 r1 r2 : ℝ) ≤ (zVar L.G L.M N A c r1 r2 : ℝ) := by
      exact_mod_cast hb.2
    exact hflow_bound _ (by linarith) (by linarith)
  | step c =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, Bool.false_eq_true, ↓reduceIte, rowRhsMain, rowRhsErr]
    have hy0 : 0 ≤ y := hy.resolve_left (by simp [isFlowTag])
    refine hpos_bound _ L.M 1 hy0 ?_
    have hsum : ((rowTerms L (.step c)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        ∑ r0 ∈ Finset.range L.M, ∑ r1 ∈ Finset.range L.M,
          (minStep r0 r1 L.M : ℝ) * (zVar L.G L.M N A c r0 r1 : ℝ) := by
      simp only [rowTerms]
      have hfm : ∀ (xs : List Nat), (∀ r0 ∈ xs, r0 < L.M) →
          ((xs.flatMap fun r0 => (List.range L.M).map (fun r1 => (L.iz c r0 r1, (minStep r0 r1 L.M : Int)))).map
            (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
          (xs.map fun r0 => ∑ r1 ∈ Finset.range L.M,
            (minStep r0 r1 L.M : ℝ) * (zVar L.G L.M N A c r0 r1 : ℝ)).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons r0 rest ih =>
          intro hlt
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                     ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
          congr 1
          rw [eval_list_map_range (ev := L.evalVar N A) (fun r1 => L.iz c r0 r1) (fun r1 => (minStep r0 r1 L.M : Int))]
          refine Finset.sum_congr rfl fun r1 hr1 => by
            rw [Int.cast_natCast, L.evalVar_iz N A hv.1 hv.2 (hlt r0 List.mem_cons_self) (Finset.mem_range.mp hr1)]
      rw [hfm (List.range L.M) (fun r0 h => List.mem_range.mp h), ← List.sum_toFinset _ List.nodup_range]
      have hts : (List.range L.M).toFinset = Finset.range L.M := by ext x; simp
      rw [hts]
    rw [hsum]
    have hst : ∑ r0 ∈ Finset.range L.M, ∑ r1 ∈ Finset.range L.M,
        (minStep r0 r1 L.M : ℝ) * (zVar L.G L.M N A c r0 r1 : ℝ) ≤
        ((cellPt L.G N (c + 1) - cellPt L.G N c : Nat) : ℝ) := by
      exact_mod_cast step_z_le (G := L.G) (M := L.M) (N := N) (c := c) (A := A) hM
    have hw := cell_width_real_le (G := L.G) (N := N) (c := c) hG
    rw [hGM_eq] at hw; linarith
  | j2Res c s =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, Bool.false_eq_true, ↓reduceIte, rowRhsMain, rowRhsErr]
    have hy0 : 0 ≤ y := hy.resolve_left (by simp [isFlowTag])
    refine hpos_bound _ (countLow L (2 * c) 2) (2 * countLow L (2 * c) 2) hy0 ?_
    have hsum : ((rowTerms L (.j2Res c s)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r0 ∈ Finset.range L.M, (zVar L.G L.M N A c r0 ((s + L.M - r0) % L.M) : ℝ)) +
        (∑ dt ∈ Finset.range 2,
          if 2 * c + dt < L.half then (if L.c0 ≤ 2 * c + dt then (eVar L.G L.M N A (2 * c + dt) s : ℝ) else 0)
          else -(fVar L.G L.M N A (2 * c + dt) s : ℝ)) := by
      simp only [rowTerms, List.map_append, List.sum_append]
      congr 1
      · rw [eval_list_map_range (ev := L.evalVar N A) (fun r0 => L.iz c r0 ((s + L.M - r0) % L.M)) (fun _ => 1)]
        refine Finset.sum_congr rfl fun r0 hr0 => by
          rw [Int.cast_one, one_mul, L.evalVar_iz N A hv.1 hv.2.1 (Finset.mem_range.mp hr0) (Nat.mod_lt _ hM)]
      · exact eval_targetCellTerms L N A (by omega) hv.2.2.1
    rw [hsum]
    have hb := j2_res_real_le (G := L.G) (M := L.M) (N := N) (c0 := L.c0) (half := L.half) (c := c) (s := s) (A := A) hcsf hG hM hv.2.2.1
    dsimp only at hb
    rw [countLow_eq_card, Nat.cast_mul 2, Nat.cast_ofNat]; linarith
  | j3Res c s =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, Bool.false_eq_true, ↓reduceIte, rowRhsMain, rowRhsErr]
    have hy0 : 0 ≤ y := hy.resolve_left (by simp [isFlowTag])
    refine hpos_bound _ (countLow L (3 * c) 3) (2 * countLow L (3 * c) 3) hy0 ?_
    have hsum : ((rowTerms L (.j3Res c s)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r0 ∈ Finset.range L.M, ∑ r1 ∈ Finset.range L.M,
          (wVar L.G L.M N A c r0 r1 ((s + 2 * L.M - r0 - r1) % L.M) : ℝ)) +
        (∑ dt ∈ Finset.range 3,
          if 3 * c + dt < L.half then (if L.c0 ≤ 3 * c + dt then (eVar L.G L.M N A (3 * c + dt) s : ℝ) else 0)
          else -(fVar L.G L.M N A (3 * c + dt) s : ℝ)) := by
      simp only [rowTerms, List.map_append, List.sum_append]
      congr 1
      · have hfm : ∀ (xs : List Nat), (∀ r0 ∈ xs, r0 < L.M) →
            ((xs.flatMap fun r0 => (List.range L.M).map (fun r1 => (L.iw c r0 r1 ((s + 2 * L.M - r0 - r1) % L.M), (1 : Int)))).map
              (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
            (xs.map fun r0 => ∑ r1 ∈ Finset.range L.M,
              (wVar L.G L.M N A c r0 r1 ((s + 2 * L.M - r0 - r1) % L.M) : ℝ)).sum := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons r0 rest ih =>
            intro hlt
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                       ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
            congr 1
            rw [eval_list_map_range (ev := L.evalVar N A) (fun r1 => L.iw c r0 r1 ((s + 2 * L.M - r0 - r1) % L.M)) (fun _ => 1)]
            refine Finset.sum_congr rfl fun r1 hr1 => by
              rw [Int.cast_one, one_mul, L.evalVar_iw N A hv.1 hv.2.1 (hlt r0 List.mem_cons_self) (Finset.mem_range.mp hr1) (Nat.mod_lt _ hM)]
        rw [hfm (List.range L.M) (fun r0 h => List.mem_range.mp h), ← List.sum_toFinset _ List.nodup_range]
        have hts : (List.range L.M).toFinset = Finset.range L.M := by ext x; simp
        rw [hts]
      · exact eval_targetCellTerms L N A (by omega) hv.2.2.1
    rw [hsum]
    have hb := j3_res_real_le (G := L.G) (M := L.M) (N := N) (c0 := L.c0) (half := L.half) (c := c) (s := s) (A := A) hcsf hG hM hv.2.2.1
    dsimp only at hb
    rw [countLow_eq_card, Nat.cast_mul 2, Nat.cast_ofNat]; linarith
  | aggJ j c =>
    simp only [validTag, decide_eq_true_eq] at hv
    simp only [isFlowTag, Bool.false_eq_true, ↓reduceIte, rowRhsMain, rowRhsErr]
    have hy0 : 0 ≤ y := hy.resolve_left (by simp [isFlowTag])
    refine hpos_bound _ (countLow L (j * c) j * L.M) (countLow L (j * c) j + (j - 1)) hy0 ?_
    have hmul : j * c + j = j * (c + 1) := by ring
    have hsum : ((rowTerms L (.aggJ j c)).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (∑ r ∈ Finset.range L.M, (eVar L.G L.M N A c r : ℝ)) +
        (∑ dt ∈ Finset.range j,
          if j * c + dt < L.half then
            (if L.c0 ≤ j * c + dt then ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (j * c + dt) r : ℝ) else 0)
          else -(∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (j * c + dt) s : ℝ))) := by
      simp only [rowTerms, List.map_append, List.sum_append]
      congr 1
      · rw [eval_list_map_range (ev := L.evalVar N A) (fun r => L.ie c r) (fun _ => 1)]
        refine Finset.sum_congr rfl fun r hr => by
          rw [Int.cast_one, one_mul, L.evalVar_ie N A hv.2.1 hv.2.2.1 (Finset.mem_range.mp hr)]
      · exact eval_aggTargetTerms L N A (by omega)
    rw [hsum]
    have hb := agg_j_real_le (G := L.G) (M := L.M) (N := N) (c0 := L.c0) (half := L.half) (j := j) (c := c) (A := A) hcsf hG hM hv.1
    dsimp only at hb
    rw [hGM_eq] at hb
    rw [countLow_eq_card, Nat.cast_mul, Nat.cast_add]; linarith
  | varUb k =>
    simp only [isFlowTag, Bool.false_eq_true, ↓reduceIte, rowRhsMain, rowRhsErr]
    have hy0 : 0 ≤ y := hy.resolve_left (by simp [isFlowTag])
    refine hpos_bound _ 1 2 hy0 ?_
    simp only [rowTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul]
    rw [Nat.cast_one, one_mul, Nat.cast_ofNat]; exact L.evalVar_ub_real_le (N := N) (A := A) hG hM k

private lemma eval_objNegTerms_eq (L : LPLayout) (N : Nat) (A : Finset Nat) (D : Nat)
    (hG : 0 < L.G) (hM : 0 < L.M) (hsub : A ⊆ Finset.Icc (L.c0 * N / L.G + 1) N)
    (h2h : 2 * L.half = L.G) (hc0 : L.c0 ≤ L.half) :
    ((objNegTerms L D).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      -(D : ℝ) * ((A.card : ℝ) - ((N - N / 2 : Nat) : ℝ)) := by
  have hhalf_pt : cellPt L.G N L.half = N / 2 := by
    unfold cellPt; rw [← h2h, show 2 * L.half = L.half * 2 by ring, Nat.mul_div_mul_left _ _ (by omega : 0 < L.half)]
  have hG_pt : cellPt L.G N L.G = N := by unfold cellPt; exact Nat.mul_div_cancel_left N hG
  have hcell_e : ∀ lo len, lo + len ≤ L.half → L.c0 ≤ lo →
      ∑ dc ∈ Finset.range len, ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (lo + dc) r : ℝ) =
        ((Finset.Ioc (cellPt L.G N lo) (cellPt L.G N (lo + len)) ∩ A).card : ℝ) := by
    intro lo len; induction len with
    | zero => intro _ _; simp
    | succ len ih =>
      intro hhi hlo
      rw [Finset.sum_range_succ, ih (by omega) hlo]
      have hse : ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (lo + len) r : ℝ) =
          ((Finset.Ioc (cellPt L.G N (lo + len)) (cellPt L.G N (lo + len + 1)) ∩ A).card : ℝ) := by
        exact_mod_cast sum_eVar_eq (G := L.G) (M := L.M) (N := N) (c := lo + len) (A := A) hM
      rw [hse, ← Nat.cast_add, show lo + (len + 1) = lo + len + 1 by omega]
      congr 1
      have hm1 := cellPt_mono (G := L.G) (N := N) (by omega : lo ≤ lo + len)
      have hm2 := cellPt_mono (G := L.G) (N := N) (by omega : lo + len ≤ lo + len + 1)
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ioc]
        constructor
        · rintro (⟨⟨h1, h2⟩, ha⟩ | ⟨⟨h1, h2⟩, ha⟩) <;> exact ⟨⟨by omega, by omega⟩, ha⟩
        · rintro ⟨⟨h1, h2⟩, ha⟩; by_cases hx : x ≤ cellPt L.G N (lo + len)
          · exact Or.inl ⟨⟨h1, hx⟩, ha⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, ha⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_Ioc] at hx1 hx2; omega
  have hcell_f : ∀ lo len, lo + len ≤ L.G → L.half ≤ lo →
      ∑ dc ∈ Finset.range len, ∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (lo + dc) s : ℝ) =
        ((Finset.Ioc (cellPt L.G N lo) (cellPt L.G N (lo + len)) \ A).card : ℝ) := by
    intro lo len; induction len with
    | zero => intro _ _; simp
    | succ len ih =>
      intro hhi hlo
      rw [Finset.sum_range_succ, ih (by omega) hlo]
      have hsf : ∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (lo + len) s : ℝ) =
          ((Finset.Ioc (cellPt L.G N (lo + len)) (cellPt L.G N (lo + len + 1)) \ A).card : ℝ) := by
        exact_mod_cast sum_fVar_eq (G := L.G) (M := L.M) (N := N) (c := lo + len) (A := A) hM
      rw [hsf, ← Nat.cast_add, show lo + (len + 1) = lo + len + 1 by omega]
      congr 1
      have hm1 := cellPt_mono (G := L.G) (N := N) (by omega : lo ≤ lo + len)
      have hm2 := cellPt_mono (G := L.G) (N := N) (by omega : lo + len ≤ lo + len + 1)
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
        constructor
        · rintro (⟨⟨h1, h2⟩, ha⟩ | ⟨⟨h1, h2⟩, ha⟩) <;> exact ⟨⟨by omega, by omega⟩, ha⟩
        · rintro ⟨⟨h1, h2⟩, ha⟩; by_cases hx : x ≤ cellPt L.G N (lo + len)
          · exact Or.inl ⟨⟨h1, hx⟩, ha⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, ha⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_sdiff, Finset.mem_Ioc] at hx1 hx2; omega
  have h1 : (((List.range L.nEc).flatMap fun dc => (List.range L.M).map fun r => (L.ie (L.c0 + dc) r, -(D : Int))).map
      (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      -(D : ℝ) * ((Finset.Ioc (cellPt L.G N L.c0) (N / 2) ∩ A).card : ℝ) := by
    have haux : ∀ (xs : List Nat), (∀ dc ∈ xs, dc < L.nEc) →
        ((xs.flatMap fun dc => (List.range L.M).map fun r => (L.ie (L.c0 + dc) r, -(D : Int))).map
          (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (xs.map fun dc => -(D : ℝ) * ∑ r ∈ Finset.range L.M, (eVar L.G L.M N A (L.c0 + dc) r : ℝ)).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons dc rest ih =>
        intro hlt
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                   ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
        congr 1
        rw [eval_list_map_range (ev := L.evalVar N A) (fun r => L.ie (L.c0 + dc) r) (fun _ => -(D : Int))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => by
          have hdc := hlt dc List.mem_cons_self
          unfold LPLayout.nEc at hdc
          rw [Int.cast_neg, Int.cast_natCast, L.evalVar_ie N A (by omega) (by omega) (Finset.mem_range.mp hr)]
    rw [haux (List.range L.nEc) (fun dc h => List.mem_range.mp h), ← List.sum_toFinset _ List.nodup_range]
    have hts : (List.range L.nEc).toFinset = Finset.range L.nEc := by ext x; simp
    rw [hts, ← Finset.mul_sum, hcell_e L.c0 L.nEc (by unfold LPLayout.nEc; omega) le_rfl,
        show L.c0 + L.nEc = L.half by unfold LPLayout.nEc; omega, hhalf_pt]
  have h2 : (((List.range L.nFc).flatMap fun dc => (List.range L.M).map fun s => (L.if_ (L.half + dc) s, (D : Int))).map
      (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
      (D : ℝ) * ((Finset.Ioc (N / 2) N \ A).card : ℝ) := by
    have haux : ∀ (xs : List Nat), (∀ dc ∈ xs, dc < L.nFc) →
        ((xs.flatMap fun dc => (List.range L.M).map fun s => (L.if_ (L.half + dc) s, (D : Int))).map
          (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum =
        (xs.map fun dc => (D : ℝ) * ∑ s ∈ Finset.range L.M, (fVar L.G L.M N A (L.half + dc) s : ℝ)).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons dc rest ih =>
        intro hlt
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
                   ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
        congr 1
        rw [eval_list_map_range (ev := L.evalVar N A) (fun s => L.if_ (L.half + dc) s) (fun _ => (D : Int))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => by
          have hdc := hlt dc List.mem_cons_self
          unfold LPLayout.nFc at hdc
          rw [Int.cast_natCast, L.evalVar_if N A (by omega) (by omega) (Finset.mem_range.mp hs)]
    rw [haux (List.range L.nFc) (fun dc h => List.mem_range.mp h), ← List.sum_toFinset _ List.nodup_range]
    have hts : (List.range L.nFc).toFinset = Finset.range L.nFc := by ext x; simp
    rw [hts, ← Finset.mul_sum, hcell_f L.half L.nFc (by unfold LPLayout.nFc; omega) le_rfl,
        show L.half + L.nFc = L.G by unfold LPLayout.nFc; omega, hG_pt, hhalf_pt]
  have hcardA : A.card = (Finset.Ioc (cellPt L.G N L.c0) (N / 2) ∩ A).card +
      (Finset.Ioc (N / 2) N ∩ A).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; constructor
      · intro hx
        have hI := Finset.mem_Icc.mp (hsub hx)
        have : cellPt L.G N L.c0 < x := by unfold cellPt; omega
        by_cases hxh : x ≤ N / 2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨this, hxh⟩, hx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hI.2⟩, hx⟩)
      · intro hx; rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).2
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_inter, Finset.mem_Ioc] at hx1 hx2; omega
  have hpart_hi := Finset.card_inter_add_card_sdiff (Finset.Ioc (N / 2) N) A
  rw [Nat.card_Ioc] at hpart_hi
  unfold objNegTerms
  rw [List.map_append, List.sum_append, h1, h2]
  have hcardAR : (A.card : ℝ) = ((Finset.Ioc (cellPt L.G N L.c0) (N / 2) ∩ A).card : ℝ) +
      ((N - N / 2 : Nat) : ℝ) - ((Finset.Ioc (N / 2) N \ A).card : ℝ) := by
    have : A.card + (Finset.Ioc (N / 2) N \ A).card =
        (Finset.Ioc (cellPt L.G N L.c0) (N / 2) ∩ A).card + (N - N / 2) := by omega
    have hR : (A.card : ℝ) + ((Finset.Ioc (N / 2) N \ A).card : ℝ) =
        ((Finset.Ioc (cellPt L.G N L.c0) (N / 2) ∩ A).card : ℝ) + ((N - N / 2 : Nat) : ℝ) := by
      exact_mod_cast this
    linarith
  nlinarith

/-- **Main Level-5 Unrestricted Dual Soundness Theorem.**
    For ANY `checkDualCert L D numB denB cErr rows = true`,
    for EVERY `N : ℕ` and EVERY consecutive-sum-free `A ⊆ Finset.Icc (L.c0 * N / L.G + 1) N`:
      `(A.card : ℝ) ≤ (numB : ℝ) / (denB : ℝ) * (N : ℝ) + (cErr : ℝ)`. -/
theorem deBruijn_dual_sound {L : LPLayout} {D numB denB cErr : Nat} {rows : List (CTag × Int)}
    (hchk : checkDualCert L D numB denB cErr rows = true)
    {N : Nat} {A : Finset Nat}
    (hsub : A ⊆ Finset.Icc (L.c0 * N / L.G + 1) N) (hcsf : ConsecutiveSumFree A) :
    (A.card : ℝ) ≤ (numB : ℝ) / (denB : ℝ) * (N : ℝ) + (cErr : ℝ) := by
  unfold checkDualCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  have hmeta := hchk.1.1
  have hG : 0 < L.G := hmeta.1
  have hM : 0 < L.M := hmeta.2.1
  have h2h : 2 * L.half = L.G := hmeta.2.2.1
  have hc0 : L.c0 ≤ L.half := hmeta.2.2.2.1
  have hD : 0 < D := hmeta.2.2.2.2.1
  have hdenB : 0 < denB := hmeta.2.2.2.2.2.1
  have hdepth : L.nv ≤ 1 <<< L.depth := hmeta.2.2.2.2.2.2
  have hrows : ∀ x ∈ rows, validTag L x.1 = true ∧ (isFlowTag x.1 = true ∨ 0 ≤ x.2) := by
    intro x hx
    have := hchk.1.2 x hx
    simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this
  have hnn : (IntTree.addList L.depth (IntTree.addList L.depth .empty (objNegTerms L D)) (scaledContribs L rows)).allNonneg = true := hchk.2.1.1
  have hmain : D * denB * L.G * L.M + 2 * denB * certRhsMain L rows ≤ 2 * numB * D * L.G * L.M := hchk.2.1.2
  have herr : D + certRhsErr L rows ≤ D * cErr := hchk.2.2
  set t0 := IntTree.addList L.depth .empty (objNegTerms L D)
  set t1 := IntTree.addList L.depth t0 (scaledContribs L rows)
  have hnonneg : 0 ≤ t1.evalSum (L.evalVar N A) L.depth 0 :=
    IntTree.evalSum_nonneg (L.evalVar_nonneg N A) L.depth 0 t1 hnn
  have hobj_lt : ∀ p ∈ objNegTerms L D, p.1 < 1 <<< L.depth := fun p hp =>
    lt_of_lt_of_le (objNegTerms_lt_nv L D p hp) hdepth
  have hrow_lt : ∀ p ∈ scaledContribs L rows, p.1 < 1 <<< L.depth := by
    intro p hp
    unfold scaledContribs at hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨⟨tag, y⟩, hmem, q, hq, rfl⟩
    have hv := (hrows (tag, y) hmem).1
    exact lt_of_lt_of_le (rowTerms_lt_nv L hM tag hv q hq) hdepth
  have hwf0 : t0.wf L.depth := IntTree.wf_addList L.depth (objNegTerms L D) .empty (IntTree.wf_empty L.depth)
  have hev1 := IntTree.evalSum_addList (ev := L.evalVar N A) L.depth (scaledContribs L rows) t0 hwf0 hrow_lt
  have hev0 := IntTree.evalSum_addList (ev := L.evalVar N A) L.depth (objNegTerms L D) .empty (IntTree.wf_empty L.depth) hobj_lt
  simp only [IntTree.evalSum, zero_add] at hev0
  have hobj_eq := eval_objNegTerms_eq L N A D hG hM hsub h2h hc0
  have hsc_eq := eval_scaledContribs_eq L N A rows
  have hrows_le :
      (rows.map (fun (tag, y) => (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)).sum ≤
        (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + (certRhsErr L rows : ℝ) := by
    unfold certRhsMain certRhsErr
    have haux : ∀ (rs : List (CTag × Int)),
        (∀ r ∈ rs, validTag L r.1 = true ∧ (isFlowTag r.1 = true ∨ 0 ≤ r.2)) →
        (rs.map (fun (tag, y) => (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)).sum ≤
          (((rs.map fun (tag, y) => if isFlowTag tag then 0 else y.toNat * rowRhsMain L tag).sum : Nat) : ℝ) *
            ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) +
          (((rs.map fun (tag, y) => if isFlowTag tag then (if y < 0 then y.natAbs else 0) else y.toNat * rowRhsErr L tag).sum : Nat) : ℝ) := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons hd rest ih =>
        intro hrs
        rcases hd with ⟨tag, y⟩
        have hhd := hrs (tag, y) List.mem_cons_self
        have h1 := eval_row_contrib_le L (N := N) hG hM hcsf tag y hhd.1 hhd.2
        have h2 := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]; linarith
    exact haux rows hrows
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden_pos : (0 : ℝ) < (denB : ℝ) := by exact_mod_cast hdenB
  have hG_pos : (0 : ℝ) < (L.G : ℝ) := by exact_mod_cast hG
  have hM_pos : (0 : ℝ) < (L.M : ℝ) := by exact_mod_cast hM
  have hhalf_ub : ((N - N / 2 : Nat) : ℝ) ≤ (N : ℝ) / 2 + 1 := by
    have : N - N / 2 ≤ N / 2 + 1 := by omega
    have hnat : 2 * (N - N / 2) ≤ N + 2 := by omega
    have hR : 2 * ((N - N / 2 : Nat) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hmain_R : (D : ℝ) * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) +
      2 * (denB : ℝ) * (certRhsMain L rows : ℝ) ≤
      2 * (numB : ℝ) * (D : ℝ) * (L.G : ℝ) * (L.M : ℝ) := by exact_mod_cast hmain
  have herr_R : (D : ℝ) + (certRhsErr L rows : ℝ) ≤ (D : ℝ) * (cErr : ℝ) := by exact_mod_cast herr
  have hcomb : (D : ℝ) * ((A.card : ℝ) - ((N - N / 2 : Nat) : ℝ)) ≤
      (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + (certRhsErr L rows : ℝ) := by
    linarith
  have hD_A : (D : ℝ) * (A.card : ℝ) ≤
      ((D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ)) * (N : ℝ) +
      ((D : ℝ) + (certRhsErr L rows : ℝ)) := by
    have : (D : ℝ) * ((N - N / 2 : Nat) : ℝ) ≤ (D : ℝ) * ((N : ℝ) / 2 + 1) :=
      mul_le_mul_of_nonneg_left hhalf_ub (le_of_lt hD_pos)
    have hmul_eq : (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) =
        (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ) * (N : ℝ) := by ring
    linarith
  have hcoef_le : (D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ) ≤
      (D : ℝ) * ((numB : ℝ) / (denB : ℝ)) := by
    have hden_GM : (0 : ℝ) < 2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) := by positivity
    push_cast
    rw [show (D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G : ℝ) * (L.M : ℝ)) =
          ((D : ℝ) * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) + 2 * (denB : ℝ) * (certRhsMain L rows : ℝ)) /
          (2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ)) by field_simp [ne_of_gt hden_pos, ne_of_gt hG_pos, ne_of_gt hM_pos]]
    rw [show (D : ℝ) * ((numB : ℝ) / (denB : ℝ)) =
          (2 * (numB : ℝ) * (D : ℝ) * (L.G : ℝ) * (L.M : ℝ)) /
          (2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ)) by field_simp [ne_of_gt hden_pos, ne_of_gt hG_pos, ne_of_gt hM_pos]]
    exact div_le_div_of_nonneg_right hmain_R (le_of_lt hden_GM)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hD_fin : (D : ℝ) * (A.card : ℝ) ≤ (D : ℝ) * ((numB : ℝ) / (denB : ℝ) * (N : ℝ) + (cErr : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hD_fin hD_pos

/-! ## 4. Tree-Merge Chunked Dual Certificate Checker (Default `maxRecDepth`) -/

/-- Exact integer accumulator merge over well-formed tries of identical depth. -/
def IntTree.merge : IntTree → IntTree → IntTree
  | .empty, b => b
  | a, .empty => a
  | .leaf u, .leaf v => .leaf (u + v)
  | .node l1 r1, .node l2 r2 => .node (l1.merge l2) (r1.merge r2)
  | a, _ => a

lemma IntTree.wf_merge : ∀ d (a b : IntTree), a.wf d → b.wf d → (a.merge b).wf d
  | _, .empty, _, _, hb => hb
  | _, a, .empty, ha, _ => by cases a <;> exact ha
  | 0, .leaf _, .leaf _, _, _ => trivial
  | 0, .node _ _, _, ha, _ => ha.elim
  | 0, .leaf _, .node _ _, _, hb => hb.elim
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨IntTree.wf_merge d l1 l2 hl1 hl2, IntTree.wf_merge d r1 r2 hr1 hr2⟩
  | _ + 1, .leaf _, _, ha, _ => ha.elim
  | _ + 1, .node _ _, .leaf _, _, hb => hb.elim

lemma IntTree.evalSum_merge {ev : Nat → ℝ} :
    ∀ d base (a b : IntTree), a.wf d → b.wf d →
      (a.merge b).evalSum ev d base = a.evalSum ev d base + b.evalSum ev d base
  | _, _, .empty, b, _, _ => by simp [IntTree.merge, IntTree.evalSum]
  | _, _, a, .empty, _, _ => by cases a <;> simp [IntTree.merge, IntTree.evalSum]
  | 0, base, .leaf u, .leaf v, _, _ => by simp [IntTree.merge, IntTree.evalSum]; ring
  | 0, _, .node _ _, _, ha, _ => ha.elim
  | 0, _, .leaf _, .node _ _, _, hb => hb.elim
  | d + 1, base, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [IntTree.merge, IntTree.evalSum]
    rw [IntTree.evalSum_merge d base l1 l2 hl1 hl2,
        IntTree.evalSum_merge d (base + (1 <<< d)) r1 r2 hr1 hr2]
    ring
  | _ + 1, _, .leaf _, _, ha, _ => ha.elim
  | _ + 1, _, .node _ _, .leaf _, _, hb => hb.elim

/-- Direct theorem accepting a pre-verified integer `IntTree` slack witness built by
    merging small row chunks — keeps every `by decide` well inside default `maxRecDepth`. -/
theorem deBruijn_dual_sound_of_merge {L : LPLayout} {D numB denB cErr : Nat}
    {rows : List (CTag × Int)} {ts : List IntTree} {tTot : IntTree}
    (hG : 0 < L.G) (hM : 0 < L.M) (h2h : 2 * L.half = L.G) (hc0 : L.c0 ≤ L.half)
    (hD : 0 < D) (hdenB : 0 < denB) (_hdepth : L.nv ≤ 1 <<< L.depth)
    (hrows : ∀ x ∈ rows, validTag L x.1 = true ∧ (isFlowTag x.1 = true ∨ 0 ≤ x.2))
    (hwf_all : ∀ t ∈ ts, t.wf L.depth)
    (hmerge : ts.foldl IntTree.merge .empty = tTot)
    (hnn : tTot.allNonneg = true)
    (heval_eq : ∀ {N : Nat} {A : Finset Nat},
      (ts.map (fun t => t.evalSum (L.evalVar N A) L.depth 0)).sum =
        ((objNegTerms L D).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum +
        ((scaledContribs L rows).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)
    (hmain : D * denB * L.G * L.M + 2 * denB * certRhsMain L rows ≤ 2 * numB * D * L.G * L.M)
    (herr : D + certRhsErr L rows ≤ D * cErr)
    {N : Nat} {A : Finset Nat}
    (hsub : A ⊆ Finset.Icc (L.c0 * N / L.G + 1) N) (hcsf : ConsecutiveSumFree A) :
    (A.card : ℝ) ≤ (numB : ℝ) / (denB : ℝ) * (N : ℝ) + (cErr : ℝ) := by
  have hfold : ∀ (xs : List IntTree) (acc : IntTree),
      acc.wf L.depth → (∀ t ∈ xs, t.wf L.depth) →
      (xs.foldl IntTree.merge acc).wf L.depth ∧
      (xs.foldl IntTree.merge acc).evalSum (L.evalVar N A) L.depth 0 =
        acc.evalSum (L.evalVar N A) L.depth 0 +
          (xs.map (fun t => t.evalSum (L.evalVar N A) L.depth 0)).sum := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
    | cons x rest ih =>
      intro acc hacc hxs
      have hx := hxs x List.mem_cons_self
      have hrest := fun t ht => hxs t (List.mem_cons_of_mem _ ht)
      obtain ⟨hwf1, hev1⟩ := ih (acc.merge x) (IntTree.wf_merge L.depth acc x hacc hx) hrest
      refine ⟨hwf1, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hev1, IntTree.evalSum_merge L.depth 0 acc x hacc hx]; ring
  have htot_eq := (hfold ts .empty (IntTree.wf_empty L.depth) hwf_all).2
  rw [hmerge] at htot_eq
  simp only [IntTree.evalSum, zero_add] at htot_eq
  have hnonneg : 0 ≤ tTot.evalSum (L.evalVar N A) L.depth 0 :=
    IntTree.evalSum_nonneg (L.evalVar_nonneg N A) L.depth 0 tTot hnn
  have hobj_eq := eval_objNegTerms_eq L N A D hG hM hsub h2h hc0
  have hsc_eq := eval_scaledContribs_eq L N A rows
  have hrows_le :
      (rows.map (fun (tag, y) => (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)).sum ≤
        (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + (certRhsErr L rows : ℝ) := by
    unfold certRhsMain certRhsErr
    have haux : ∀ (rs : List (CTag × Int)),
        (∀ r ∈ rs, validTag L r.1 = true ∧ (isFlowTag r.1 = true ∨ 0 ≤ r.2)) →
        (rs.map (fun (tag, y) => (y : ℝ) * ((rowTerms L tag).map (fun p => (p.2 : ℝ) * L.evalVar N A p.1)).sum)).sum ≤
          (((rs.map fun (tag, y) => if isFlowTag tag then 0 else y.toNat * rowRhsMain L tag).sum : Nat) : ℝ) *
            ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) +
          (((rs.map fun (tag, y) => if isFlowTag tag then (if y < 0 then y.natAbs else 0) else y.toNat * rowRhsErr L tag).sum : Nat) : ℝ) := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons hd rest ih =>
        intro hrs
        rcases hd with ⟨tag, y⟩
        have hhd := hrs (tag, y) List.mem_cons_self
        have h1 := eval_row_contrib_le L (N := N) hG hM hcsf tag y hhd.1 hhd.2
        have h2 := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]; linarith
    exact haux rows hrows
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden_pos : (0 : ℝ) < (denB : ℝ) := by exact_mod_cast hdenB
  have hG_pos : (0 : ℝ) < (L.G : ℝ) := by exact_mod_cast hG
  have hM_pos : (0 : ℝ) < (L.M : ℝ) := by exact_mod_cast hM
  have hhalf_ub : ((N - N / 2 : Nat) : ℝ) ≤ (N : ℝ) / 2 + 1 := by
    have hnat : 2 * (N - N / 2) ≤ N + 2 := by omega
    have hR : 2 * ((N - N / 2 : Nat) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hmain_R : (D : ℝ) * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) +
      2 * (denB : ℝ) * (certRhsMain L rows : ℝ) ≤
      2 * (numB : ℝ) * (D : ℝ) * (L.G : ℝ) * (L.M : ℝ) := by exact_mod_cast hmain
  have herr_R : (D : ℝ) + (certRhsErr L rows : ℝ) ≤ (D : ℝ) * (cErr : ℝ) := by exact_mod_cast herr
  have hsum_eq := heval_eq (N := N) (A := A)
  have hcomb : (D : ℝ) * ((A.card : ℝ) - ((N - N / 2 : Nat) : ℝ)) ≤
      (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) + (certRhsErr L rows : ℝ) := by
    linarith
  have hD_A : (D : ℝ) * (A.card : ℝ) ≤
      ((D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ)) * (N : ℝ) +
      ((D : ℝ) + (certRhsErr L rows : ℝ)) := by
    have : (D : ℝ) * ((N - N / 2 : Nat) : ℝ) ≤ (D : ℝ) * ((N : ℝ) / 2 + 1) :=
      mul_le_mul_of_nonneg_left hhalf_ub (le_of_lt hD_pos)
    have hmul_eq : (certRhsMain L rows : ℝ) * ((N : ℝ) / ((L.G * L.M : Nat) : ℝ)) =
        (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ) * (N : ℝ) := by ring
    linarith
  have hcoef_le : (D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G * L.M : Nat) : ℝ) ≤
      (D : ℝ) * ((numB : ℝ) / (denB : ℝ)) := by
    have hden_GM : (0 : ℝ) < 2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) := by positivity
    rw [Nat.cast_mul]
    rw [show (D : ℝ) / 2 + (certRhsMain L rows : ℝ) / ((L.G : ℝ) * (L.M : ℝ)) =
          ((D : ℝ) * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ) + 2 * (denB : ℝ) * (certRhsMain L rows : ℝ)) /
          (2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ)) by field_simp [ne_of_gt hden_pos, ne_of_gt hG_pos, ne_of_gt hM_pos]]
    rw [show (D : ℝ) * ((numB : ℝ) / (denB : ℝ)) =
          (2 * (numB : ℝ) * (D : ℝ) * (L.G : ℝ) * (L.M : ℝ)) /
          (2 * (denB : ℝ) * (L.G : ℝ) * (L.M : ℝ)) by field_simp [ne_of_gt hden_pos, ne_of_gt hG_pos, ne_of_gt hM_pos]]
    exact div_le_div_of_nonneg_right hmain_R (le_of_lt hden_GM)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hD_fin : (D : ℝ) * (A.card : ℝ) ≤ (D : ℝ) * ((numB : ℝ) / (denB : ℝ) * (N : ℝ) + (cErr : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hD_fin hD_pos

end Erdos867DeBruijn
