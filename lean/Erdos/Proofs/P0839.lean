import Mathlib
import Erdos.Proofs.P0867

/-! # Erdos 839 - an infinite sum-of-consecutive-free sequence of upper density `>= 13837/25200`

Blueprint and honesty notes: `problems/0839/README.md`.

This file glues the single-scale construction of `Erdos.Proofs.P0867` (greedy set of `L ∪ X_0(w)`, table
`G = 420, Q = 24, c_0 = 53`, density `13837/25200`) over a rapidly growing sequence of scales `w_0 < w_1 < ...`
and runs ONE greedy pass over the union of all scales.  The part of `P0867` that is reused unchanged:
`greedyBelow`/`Keep` (the greedy scan), `greedy_csf`, `greedy_rejected`, `pure_of_noDefect`, `pure_window_not_in_Xem`,
`pure_window_X0`, `X0_on_cell`, `M1`, `M2`, `Rej`, `card_M1_le`, `card_M2_le`, `WinOf`, `winOf_unique`, `win_facts`,
`ExplSet_card`, `X0_card`, `sum_FcntB`.  New here: the single-scale count in the presence of an arbitrary
set `L` of lower-scale elements (section 2), the infinite sequence and its CSF property (section 3), the
upper density (section 4).

Upstream definitions are copied verbatim from formal-conjectures c83a94d
(`FormalConjectures/ErdosProblems/839.lean`, `FormalConjecturesForMathlib/Data/Set/Density.lean`; Apache-2.0).
-/

namespace Erdos839Night
open Finset Erdos867Night

/-! ## Upstream definitions (verbatim, `β := ℕ`) -/

/-- A sequence `a : ℕ → ℕ` is "sum-of-consecutive-free" if no term equals the sum of a contiguous block of
earlier terms.  (Verbatim from upstream `Erdos839.SumOfConsecutiveFree`, formal-conjectures c83a94d.) -/
def SumOfConsecutiveFree (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ j k : ℕ, j ≤ k → k < i →
    a i ≠ ∑ l ∈ Finset.Icc j k, a l

/-- Upstream `Set.partialDensity`, with `β := ℕ` (verbatim body). -/
noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Upstream `Set.upperDensity`, with `β := ℕ` (verbatim body): the limsup of the partial densities. -/
noncomputable def upperDensity (S : Set ℕ) (A : Set ℕ := Set.univ) : ℝ :=
  Filter.atTop.limsup fun (b : ℕ) ↦ partialDensity S A b

/-- non-vacuity of the copied definition: the sequence `1, 2, 3, ...` is not sum-of-consecutive-free
(`3 = 1 + 2`), so `SumOfConsecutiveFree` is a genuine restriction. -/
theorem not_scf_succ : ¬ SumOfConsecutiveFree (fun n => n + 1) := by
  intro h
  exact h 2 0 1 (by norm_num) (by norm_num) (by decide)


/-! ## 1. The greedy scan does not depend on the ground set above `x` -/

theorem keep_iff_of_agree (X X' : Finset ℕ) :
    ∀ x : ℕ, (∀ y, y ≤ x → (y ∈ X ↔ y ∈ X')) → (Keep X x ↔ Keep X' x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h
    have hgb : greedyBelow X x = greedyBelow X' x := by
      ext y
      rw [mem_greedyBelow, mem_greedyBelow]
      constructor
      · rintro ⟨hy, hk⟩
        exact ⟨hy, (ih y hy (fun z hz => h z (by omega))).mp hk⟩
      · rintro ⟨hy, hk⟩
        exact ⟨hy, (ih y hy (fun z hz => h z (by omega))).mpr hk⟩
    unfold Keep
    rw [hgb, h x le_rfl]

/-! ## 2. One scale in the presence of lower scales

`L` is the (finite) set of ground-set elements of the lower scales; the only hypothesis is `∑ L < 53 w`.
`Ag L w` is the greedy set of `L ∪ X_0(w)` below `420 w + 1`. -/

section Core
variable {L : Finset ℕ} {w : ℕ}

/-- the greedy set of the gluing step -/
noncomputable def Ag (L : Finset ℕ) (w : ℕ) : Finset ℕ := greedyBelow (L ∪ X0 w) (420 * w + 1)

theorem L_lt (hL : ∑ l ∈ L, l < 53 * w) {l : ℕ} (hl : l ∈ L) : l < 53 * w :=
  lt_of_le_of_lt (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hl) hL

theorem Y_bound (hL : ∑ l ∈ L, l < 53 * w) : ∀ x ∈ L ∪ X0 w, x ≤ 420 * w := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · have := L_lt hL h; omega
  · exact X0_bounds w x h

theorem Ag_sub_csf (hL : ∑ l ∈ L, l < 53 * w) :
    Ag L w ⊆ L ∪ X0 w ∧ ConsecutiveSumFree (Ag L w) :=
  greedy_csf (L ∪ X0 w) (420 * w) (Y_bound hL)

theorem Ag_low (hL : ∑ l ∈ L, l < 53 * w) {a : ℕ} (ha : a ∈ Ag L w) (h : a < 53 * w) : a ∈ L := by
  have := (Ag_sub_csf hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · exact h1
  · have := X0_lo h1; omega

theorem Ag_high (hL : ∑ l ∈ L, l < 53 * w) {a : ℕ} (ha : a ∈ Ag L w) (h : 53 * w ≤ a) : a ∈ X0 w := by
  have := (Ag_sub_csf hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · have := L_lt hL h1; omega
  · exact h1

theorem Ag_lt {a : ℕ} (ha : a ∈ Ag L w) : a < 420 * w + 1 :=
  ((mem_greedyBelow _ _ _).mp ha).1

theorem Ag_lt' (hL : ∑ l ∈ L, l < 53 * w) {a : ℕ} (ha : a ∈ Ag L w) : a < 420 * w := by
  have := (Ag_sub_csf hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · have := L_lt hL h1; omega
  · exact X0_lt h1

/-- generalised marker counting: windows through a marked element, with `j < J`, `p < P` -/
theorem card_le_markers_gen {A S M : Finset ℕ} {J P : ℕ}
    (h : ∀ x ∈ S, ∃ a ∈ M, ∃ j, j < J ∧ ∃ p, p < P ∧ WinOf A x a j p) : S.card ≤ J * P * M.card := by
  choose! fa hfa fj hfj fp hfp hwin using h
  have : S.card ≤ (M ×ˢ (Finset.range J ×ˢ Finset.range P)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (fa x, fj x, fp x))
    · intro x hx
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe, Set.mem_Iio]
      exact ⟨hfa x hx, hfj x hx, hfp x hx⟩
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      exact winOf_unique (hwin x hx) (by rw [h1, h2, h3]; exact hwin y hy)
  calc S.card ≤ _ := this
    _ = J * P * M.card := by
      simp only [Finset.card_product, Finset.card_range]; ring

/-- the largest element of `Ag L w` below `53 w` (the boundary between lower scales and `X_0(w)`) -/
noncomputable def bmark (L : Finset ℕ) (w : ℕ) : ℕ :=
  ((Ag L w).filter (fun a => a < 53 * w)).sup id

/-- A window of `Ag L w` containing an element below `53 w` (so an element of `L`) and summing to an element
of `X_0(w)` passes through the boundary marker `bmark`, and has at most `|L| + 7` elements. -/
theorem rejected_low (hL : ∑ l ∈ L, l < 53 * w) {u : ℕ} (hu : L.card ≤ u) {m n y : ℕ}
    (hy : y ∈ X0 w) (_hcard : 2 ≤ (Finset.Icc m n ∩ Ag L w).card)
    (hsum : ∑ a ∈ Finset.Icc m n ∩ Ag L w, a = y)
    (hex : ∃ a ∈ Finset.Icc m n ∩ Ag L w, a < 53 * w) :
    ∃ j, j < u + 8 ∧ ∃ p, p < u + 8 ∧ WinOf (Ag L w) y (bmark L w) j p := by
  classical
  have hy53 : 53 * w ≤ y := X0_lo hy
  set A := Ag L w with hA
  set W := Finset.Icc m n ∩ A with hW
  have hWA : W ⊆ A := Finset.inter_subset_right
  set Wl := W.filter (fun a => a < 53 * w) with hWl
  set Wh := W.filter (fun a => ¬ a < 53 * w) with hWh
  have hWl_sub : Wl ⊆ L := by
    intro a ha
    obtain ⟨haW, hlt⟩ := Finset.mem_filter.mp ha
    exact Ag_low hL (hWA haW) hlt
  have hWl_card : Wl.card ≤ L.card := Finset.card_le_card hWl_sub
  have hsplit : Wl.card + Wh.card = W.card := Finset.card_filter_add_card_filter_not _
  have hWh_sum : ∑ a ∈ Wh, a ≤ y := by
    rw [← hsum]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hWh_card : Wh.card ≤ 7 := by
    have := Finset.card_nsmul_le_sum Wh (fun a => a) (53 * w) (fun a ha => by
      have := (Finset.mem_filter.mp ha).2; show 53 * w ≤ a; omega)
    simp only [smul_eq_mul] at this
    have hy420 : y < 420 * w := X0_lt hy
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hWh_ne : Wh.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hWsub : W ⊆ Wl := by
      intro x hx
      by_contra hxl
      have : x ∈ Wh := Finset.mem_filter.mpr ⟨hx, fun h => hxl (Finset.mem_filter.mpr ⟨hx, h⟩)⟩
      rw [hne] at this
      simp at this
    have h1 : ∑ a ∈ W, a ≤ ∑ l ∈ L, l := Finset.sum_le_sum_of_subset (hWsub.trans hWl_sub)
    omega
  obtain ⟨a0, ha0W, ha0lt⟩ : ∃ a ∈ W, a < 53 * w := hex
  obtain ⟨v, hv⟩ := hWh_ne
  obtain ⟨hvW, hv53⟩ := Finset.mem_filter.mp hv
  have hv53' : 53 * w ≤ v := by omega
  have hne : (A.filter (fun a => a < 53 * w)).Nonempty :=
    ⟨a0, Finset.mem_filter.mpr ⟨hWA ha0W, ha0lt⟩⟩
  have hb_mem : bmark L w ∈ A.filter (fun a => a < 53 * w) := by
    obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne id
    unfold bmark
    rw [hbeq]
    exact hb
  have hb_le : ∀ a ∈ A.filter (fun a => a < 53 * w), a ≤ bmark L w := fun a ha =>
    Finset.le_sup (f := id) ha
  obtain ⟨hbA, hblt⟩ := Finset.mem_filter.mp hb_mem
  have ha0b : a0 ≤ bmark L w := hb_le a0 (Finset.mem_filter.mpr ⟨hWA ha0W, ha0lt⟩)
  have ha0m := (Finset.mem_Icc.mp (Finset.mem_inter.mp ha0W).1)
  have hvn := (Finset.mem_Icc.mp (Finset.mem_inter.mp hvW).1)
  have hbW : bmark L w ∈ W :=
    Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbA⟩
  have hp_sub : W.filter (· < bmark L w) ⊆ Wl := by
    intro x hx
    obtain ⟨hxW, hxb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxW, by omega⟩
  refine ⟨W.card, by omega, (W.filter (· < bmark L w)).card, ?_, m, n, hbW, rfl, rfl, hsum⟩
  have := Finset.card_le_card hp_sub
  omega

/-- **Lemma 4 for a window all of whose elements are `≥ 53 w`** (the old `rejected_cases`): such a window has
a defect pair, or is a pure window in an emitter cell, in which case its sum is an explained top element. -/
theorem rejected_high (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {m n y : ℕ} (hy : y ∈ X0 w)
    (hcard : 2 ≤ (Finset.Icc m n ∩ Ag L w).card)
    (hsum : ∑ u ∈ Finset.Icc m n ∩ Ag L w, u = y)
    (hhigh : ∀ u ∈ Finset.Icc m n ∩ Ag L w, 53 * w ≤ u) :
    (∃ a ∈ Finset.Icc m n ∩ Ag L w, ∃ a' ∈ Finset.Icc m n ∩ Ag L w,
        DefectPair w (Ag L w) (X0 w) a a') ∨ (y ∉ Xem w ∧ Explained w y) := by
  by_cases hdef : ∃ a ∈ Finset.Icc m n ∩ Ag L w, ∃ a' ∈ Finset.Icc m n ∩ Ag L w,
      DefectPair w (Ag L w) (X0 w) a a'
  · exact Or.inl hdef
  right
  push_neg at hdef
  set A := Ag L w with hAdef
  set W := Finset.Icc m n ∩ A with hW
  have hWA : W ⊆ A := Finset.inter_subset_right
  have hWX : W ⊆ X0 w := fun u hu => Ag_high hL (hWA hu) (hhigh u hu)
  obtain ⟨hc7, hpair, hlow⟩ := win_facts (A := W) (X := W) hw (Finset.Subset.refl W) hhigh
    (Finset.Subset.refl W) hsum (X0_lt hy) hcard
  have hconv : ∀ u ∈ A, ∀ v ∈ W, ∀ v' ∈ W, v ≤ u → u ≤ v' → u ∈ W := by
    intro u hu v hv v' hv' h1 h2
    have hv1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv).1)
    have hv2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv').1)
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu⟩
  obtain ⟨hA, hB⟩ := pure_of_noDefect (A := A) (X := X0 w) hw W hWA hconv hlow hdef
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  set a₀ := W.min' hne with ha₀def
  set b₀ := W.max' hne with hb₀def
  have ha₀ : a₀ ∈ W := Finset.min'_mem W hne
  have hb₀ : b₀ ∈ W := Finset.max'_mem W hne
  have hab : a₀ < b₀ := Finset.min'_lt_max'_of_card W (by omega)
  have ha₀low : a₀ < 210 * w := hlow a₀ ha₀ b₀ hb₀ hab
  have ha₀X : 53 * w ≤ a₀ := hhigh a₀ ha₀
  set c := a₀ / w with hc
  have hc1 : 53 ≤ c := (Nat.le_div_iff_mul_le hw).mpr ha₀X
  have hc2 : c < 210 := (Nat.div_lt_iff_lt_mul hw).mpr (by linarith)
  have hcellW : ∀ v ∈ W, c * w ≤ v ∧ v < (c + 1) * w := by
    intro v hv
    have hvc : v / w = c := (hA a₀ ha₀ v hv).symm
    exact ⟨(Nat.le_div_iff_mul_le hw).mp (le_of_eq hvc.symm),
      (Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩
  have hset : Finset.Icc a₀ b₀ ∩ X0 w = W := by
    ext z
    constructor
    · intro hz
      exact hB z (Finset.mem_inter.mp hz).2 a₀ ha₀ b₀ hb₀
        (Finset.mem_Icc.mp (Finset.mem_inter.mp hz).1).1
        (Finset.mem_Icc.mp (Finset.mem_inter.mp hz).1).2
    · intro hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le W z hz, Finset.le_max' W z hz⟩,
        hWX hz⟩
  have hcard' : (Finset.Icc a₀ b₀ ∩ X0 w).card = W.card := by rw [hset]
  have hcell' : ∀ z ∈ Finset.Icc a₀ b₀ ∩ X0 w, c * w ≤ z ∧ z < (c + 1) * w := by
    rw [hset]; exact hcellW
  have hnot := pure_window_not_in_Xem (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀) hw hc1 hc2
    hcard hc7 hcard' hcell'
  obtain ⟨hlo', hhi', hmem⟩ := pure_window_X0 (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀)
    hw hc1 hc2 hcard hcard' hcell'
  rw [hset, hsum] at hnot hlo' hhi' hmem
  have hlen : 0 < (Etab c).length := by
    have h1 := hcellW a₀ ha₀
    exact List.length_pos_of_mem ((X0_on_cell hc1 hc2 h1.1 h1.2).mp (hWX ha₀))
  have e : y / w / W.card = c := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le
    · have : c * (w * W.card) = W.card * (c * w) := by ring
      omega
    · have : (c + 1) * (w * W.card) = W.card * ((c + 1) * w) := by ring
      omega
  refine ⟨hnot, X0_top_of_not_Xem hy hnot, W.card, hcard, hc7, ?_, ?_⟩
  · rw [e]; exact hlen
  · rw [e]; exact hmem

/-- A rejected, unexplained `y` whose window is high is the sum of a window of size `< 8` through a marker. -/
theorem rejected_marker_high (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {m n y : ℕ} (hy : y ∈ X0 w)
    (hcard : 2 ≤ (Finset.Icc m n ∩ Ag L w).card)
    (hsum : ∑ u ∈ Finset.Icc m n ∩ Ag L w, u = y)
    (hhigh : ∀ u ∈ Finset.Icc m n ∩ Ag L w, 53 * w ≤ u) (hne : ¬ Explained w y) :
    ∃ a ∈ Ag L w, ∃ a', IsSucc (Ag L w) a a' ∧
      (a / w < a' / w ∨ ∃ y' ∈ X0 w, y' ∉ Ag L w ∧ y' < 210 * w ∧ a < y' ∧ y' < a' ∧
        y' + 53 * w < y) ∧
      ∃ j, j < 8 ∧ ∃ p, p < 8 ∧ WinOf (Ag L w) y a j p := by
  rcases rejected_high hL hw hy hcard hsum hhigh with ⟨a, haW, a', ha'W, hdp⟩ | ⟨_, hexp⟩
  swap
  · exact absurd hexp hne
  have hWA : Finset.Icc m n ∩ Ag L w ⊆ Ag L w := Finset.inter_subset_right
  obtain ⟨hc7, hpair, _⟩ := win_facts (A := Finset.Icc m n ∩ Ag L w) (X := Finset.Icc m n ∩ Ag L w) hw
    (Finset.Subset.refl _) hhigh (Finset.Subset.refl _) hsum (X0_lt hy) hcard
  have haA : a ∈ Ag L w := (Finset.mem_inter.mp haW).2
  obtain ⟨hsucc, hT⟩ := hdp
  refine ⟨a, haA, a', hsucc, ?_, (Finset.Icc m n ∩ Ag L w).card, by omega,
    ((Finset.Icc m n ∩ Ag L w).filter (· < a)).card,
    lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega), m, n, haW, rfl, rfl, hsum⟩
  rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a'⟩
  · exact Or.inl h
  · right
    refine ⟨y', hy'X, hy'A, hy'210, hay', hy'a', ?_⟩
    have h1 := hpair a haW a' ha'W (by have := hsucc.2.2.1; omega)
    have h2 := hhigh a haW
    omega

open Classical in
/-- **The recursion.**  The rejected, unexplained elements of `X_0(w)` below `t` number at most
`(u+8)² + 64 (420 + |Rej(t - 53 w)|)`, where `u ≥ |L|`. -/
theorem bad_le (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {u : ℕ} (hu : L.card ≤ u) (t : ℕ) :
    ((X0 w).filter (fun y => y ∉ Ag L w ∧ y < t ∧ ¬ Explained w y)).card ≤
      (u + 8) * (u + 8) + 64 * (420 + (Rej w (Ag L w) (X0 w) (t - 53 * w)).card) := by
  classical
  set A := Ag L w with hAdef
  set S := (X0 w).filter (fun y => y ∉ A ∧ y < t ∧ ¬ Explained w y) with hS
  set S1 := S.filter (fun y => ∃ m n, 2 ≤ (Finset.Icc m n ∩ A).card ∧
    ∑ a ∈ Finset.Icc m n ∩ A, a = y ∧ ∃ a ∈ Finset.Icc m n ∩ A, a < 53 * w) with hS1
  set S2 := S.filter (fun y => ¬ ∃ m n, 2 ≤ (Finset.Icc m n ∩ A).card ∧
    ∑ a ∈ Finset.Icc m n ∩ A, a = y ∧ ∃ a ∈ Finset.Icc m n ∩ A, a < 53 * w) with hS2
  have hSS : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have h1 : S1.card ≤ (u + 8) * (u + 8) * ({bmark L w} : Finset ℕ).card := by
    apply card_le_markers_gen
    intro y hy
    obtain ⟨hyS, m, n, hcard, hsum, hex⟩ := Finset.mem_filter.mp hy
    have hyX := (Finset.mem_filter.mp hyS).1
    obtain ⟨j, hj, p, hp, hwin⟩ := rejected_low hL hu hyX hcard hsum hex
    exact ⟨bmark L w, Finset.mem_singleton_self _, j, hj, p, hp, hwin⟩
  have h2 : S2.card ≤ 8 * 8 * (M1 w A ∪ M2 w A (X0 w) (t - 53 * w)).card := by
    apply card_le_markers_gen
    intro y hy
    obtain ⟨hyS, hnot⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyX, hyA, hyt, hexp⟩ := Finset.mem_filter.mp hyS
    have hy0 : 0 < y := lt_of_lt_of_le (by omega : 0 < 53 * w) (X0_lo hyX)
    obtain ⟨m, n, hn, hcard, hsum⟩ := greedy_rejected (L ∪ X0 w) (420 * w)
      (Finset.mem_union_right _ hyX) hy0 (X0_bounds w y hyX) hyA
    have hcard : 2 ≤ (Finset.Icc m n ∩ A).card := hcard
    have hsum : ∑ a ∈ Finset.Icc m n ∩ A, a = y := hsum
    have hhigh : ∀ a ∈ Finset.Icc m n ∩ A, 53 * w ≤ a := by
      intro a ha
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨m, n, hcard, hsum, a, ha, hlt⟩
    obtain ⟨a, haA, a', hsucc, hT, j, hj, p, hp, hwin⟩ :=
      rejected_marker_high hL hw hyX hcard hsum hhigh hexp
    refine ⟨a, ?_, j, hj, p, hp, hwin⟩
    rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a', hy'y⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, y', hy'X, hy'A,
        by omega, hy'210, hay', hy'a'⟩)
  have hu1 := Finset.card_union_le (M1 w A) (M2 w A (X0 w) (t - 53 * w))
  have hM1 := card_M1_le (A := A) hw (fun a ha => Ag_lt' hL ha)
  have hM2 := card_M2_le (w := w) (t := t - 53 * w) (A := A) (X := X0 w)
  rw [Finset.card_singleton] at h1
  omega

/-- the level bounds: `levB B 0 = 0`, `levB B (i+1) = B + 64 (420 + levB B i)` -/
def levB (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => B + 64 * (420 + levB B i)

open Classical in
theorem rej_rec_aug (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {u : ℕ} (hu : L.card ≤ u) (t : ℕ) :
    (Rej w (Ag L w) (X0 w) t).card ≤
      (u + 8) * (u + 8) + 64 * (420 + (Rej w (Ag L w) (X0 w) (t - 53 * w)).card) := by
  refine le_trans (Finset.card_le_card ?_) (bad_le hL hw hu t)
  intro y hy
  obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyX, hyA, hyt, fun h => by have := h.1; omega⟩

theorem rej_level_aug (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {u : ℕ} (hu : L.card ≤ u) :
    ∀ i : ℕ, (Rej w (Ag L w) (X0 w) ((1 + i) * (53 * w))).card ≤ levB ((u + 8) * (u + 8)) i := by
  intro i
  induction i with
  | zero =>
    simp only [levB, Nat.le_zero, Finset.card_eq_zero]
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    have := X0_lo hyX
    have e : (1 + 0) * (53 * w) = 53 * w := by ring
    omega
  | succ i ih =>
    have h := rej_rec_aug hL hw hu ((1 + (i + 1)) * (53 * w))
    have e : (1 + (i + 1)) * (53 * w) - 53 * w = (1 + i) * (53 * w) := by
      have : (1 + (i + 1)) * (53 * w) = (1 + i) * (53 * w) + 53 * w := by ring
      omega
    rw [e] at h
    simp only [levB]
    omega

/-- the total error at one scale, as a function of `u ≥ |L|` -/
def Ebd (u : ℕ) : ℕ := (u + 8) * (u + 8) + 64 * (420 + levB ((u + 8) * (u + 8)) 3)

open Classical in
/-- The rejected, non-explained elements of `X_0(w)`: at most `Ebd u`. -/
theorem bad_total (hL : ∑ l ∈ L, l < 53 * w) (hw : 0 < w) {u : ℕ} (hu : L.card ≤ u) :
    ((X0 w).filter (fun y => y ∉ Ag L w ∧ ¬ Explained w y)).card ≤ Ebd u := by
  classical
  have h1 := bad_le hL hw hu (420 * w)
  have h2 : (Rej w (Ag L w) (X0 w) (420 * w - 53 * w)).card ≤ levB ((u + 8) * (u + 8)) 3 := by
    refine le_trans (Finset.card_le_card ?_) (rej_level_aug hL hw hu 3)
    intro y hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyX, hyA, by omega, hy210⟩
  have h3 : ((X0 w).filter (fun y => y ∉ Ag L w ∧ ¬ Explained w y)).card ≤
      ((X0 w).filter (fun y => y ∉ Ag L w ∧ y < 420 * w ∧ ¬ Explained w y)).card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyX, hyA, hne⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyX, hyA, X0_lt hyX, hne⟩
  unfold Ebd
  omega

open Classical in
theorem rej_subset_aug :
    X0 w \ Ag L w ⊆ (X0 w).filter (fun y => y ∉ Ag L w ∧ ¬ Explained w y) ∪ ExplSet w := by
  intro x hx
  obtain ⟨hxX, hxA⟩ := Finset.mem_sdiff.mp hx
  by_cases hE : Explained w x
  · apply Finset.mem_union_right
    unfold ExplSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hE.1, X0_lt hxX⟩, hE⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX, hxA, hE⟩)

open Classical in
/-- **The counting theorem at one scale.**  If `|L| ≤ u` and `∑ L < 53 w` (`w = 10080 q`), then
`|Ag L w| ≥ 2324616 q - Ebd u`. -/
theorem main_count_aug {q : ℕ} (hq : 0 < q) {u : ℕ} (hL : ∑ l ∈ L, l < 53 * (10080 * q))
    (hu : L.card ≤ u) : 2324616 * q ≤ (Ag L (10080 * q)).card + Ebd u := by
  have hw0 : 0 < 10080 * q := by omega
  have h1 := Finset.card_sdiff_add_card_inter (X0 (10080 * q)) (Ag L (10080 * q))
  have h1' : (X0 (10080 * q) ∩ Ag L (10080 * q)).card ≤ (Ag L (10080 * q)).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h2 : (X0 (10080 * q) \ Ag L (10080 * q)).card ≤
      ((X0 (10080 * q)).filter (fun y => y ∉ Ag L (10080 * q) ∧ ¬ Explained (10080 * q) y)).card +
        (ExplSet (10080 * q)).card :=
    le_trans (Finset.card_le_card rej_subset_aug) (Finset.card_union_le _ _)
  have h3 := bad_total hL hw0 hu
  have h4 := ExplSet_card hq
  have h5 : ∑ k ∈ Finset.Ico 210 420, Fcnt k = 576744 := by
    rw [Finset.sum_congr rfl (fun k _ => Fcnt_eq k)]
    exact sum_FcntB
  rw [h5] at h4
  have h6 := X0_card hq
  omega

end Core

/-! ## 3. The scales and the infinite ground set -/

section Global

/-- scale parameters: `q_{t+1}` dominates `N_t`, `N_t²` and `(t+1) · Ebd(N_t)` -/
def qseq : ℕ → ℕ
  | 0 => 1
  | t + 1 =>
    4233600 * qseq t + (4233600 * qseq t) * (4233600 * qseq t) +
      (t + 1) * Ebd (4233600 * qseq t) + 1

/-- scale width `w_t = 10080 q_t` -/
def Wd (t : ℕ) : ℕ := 10080 * qseq t

/-- the top `N_t = 420 w_t` of scale `t` -/
def Nn (t : ℕ) : ℕ := 420 * Wd t

theorem Nn_eq (t : ℕ) : Nn t = 4233600 * qseq t := by unfold Nn Wd; ring

theorem qseq_succ (t : ℕ) :
    qseq (t + 1) = Nn t + Nn t * Nn t + (t + 1) * Ebd (Nn t) + 1 := by
  rw [Nn_eq]; rfl

theorem qseq_pos (t : ℕ) : 0 < qseq t := by
  cases t with
  | zero => show 0 < 1; norm_num
  | succ t => rw [qseq_succ]; omega

theorem Nn_lt_q (t : ℕ) : Nn t < qseq (t + 1) := by rw [qseq_succ]; omega

theorem q_le_Nn (t : ℕ) : qseq t ≤ Nn t := by rw [Nn_eq]; omega

theorem qseq_lt_succ (t : ℕ) : qseq t < qseq (t + 1) := lt_of_le_of_lt (q_le_Nn t) (Nn_lt_q t)

theorem qseq_mono : Monotone qseq := monotone_nat_of_le_succ (fun t => (qseq_lt_succ t).le)

theorem Nn_mono : Monotone Nn := fun s t h => by
  rw [Nn_eq, Nn_eq]; have := qseq_mono h; omega

theorem Wd_mono : Monotone Wd := fun s t h => by
  unfold Wd; have := qseq_mono h; omega

theorem lt_qseq (t : ℕ) : t < qseq t := by
  induction t with
  | zero => show 0 < 1; norm_num
  | succ t ih => have := qseq_lt_succ t; omega

theorem lt_Nn (t : ℕ) : t < Nn t := lt_of_lt_of_le (lt_qseq t) (q_le_Nn t)

theorem Nn_lt_53Wd (t : ℕ) : Nn t < 53 * Wd (t + 1) := by
  have := Nn_lt_q t; unfold Wd; omega

theorem Nn_sq_lt (t : ℕ) : Nn t * Nn t < 53 * Wd (t + 1) := by
  have := qseq_succ t; unfold Wd; omega

theorem Ebd_mul_le (t : ℕ) : (t + 1) * Ebd (Nn t) ≤ qseq (t + 1) := by
  rw [qseq_succ]; omega

/-- the bound on the lower-scale elements at scale `t` -/
def Pb : ℕ → ℕ
  | 0 => 0
  | t + 1 => Nn t

theorem Nn_le_Pb {s t : ℕ} (h : s < t) : Nn s ≤ Pb t := by
  cases t with
  | zero => omega
  | succ t => exact Nn_mono (by omega)

theorem Pb_sq_lt (t : ℕ) : Pb t * Pb t < 53 * Wd t := by
  cases t with
  | zero => show 0 * 0 < 53 * (10080 * 1); norm_num
  | succ t => exact Nn_sq_lt t

theorem Pb_Ebd_le {t : ℕ} (ht : 1 ≤ t) : t * Ebd (Pb t) ≤ qseq t := by
  cases t with
  | zero => omega
  | succ t => exact Ebd_mul_le t

open Classical in
/-- the ground set up to scale `t`, truncated at `N_t` -/
noncomputable def Ysc (t : ℕ) : Finset ℕ :=
  (Finset.range (Nn t + 1)).filter (fun x => ∃ s, x ∈ X0 (Wd s))

theorem mem_Ysc {t x : ℕ} : x ∈ Ysc t ↔ x ≤ Nn t ∧ ∃ s, x ∈ X0 (Wd s) := by
  unfold Ysc
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem X0_scale_gt {s t x : ℕ} (hst : t < s) (hx : x ∈ X0 (Wd s)) : Nn t < x := by
  have h1 := X0_lo hx
  have h2 := Wd_mono (show t + 1 ≤ s by omega)
  have h3 := Nn_lt_53Wd t
  omega

/-- the lower-scale elements at scale `t` -/
noncomputable def Lset (t : ℕ) : Finset ℕ := Ysc t \ X0 (Wd t)

theorem X0_sub_Ysc (t : ℕ) : X0 (Wd t) ⊆ Ysc t := by
  intro x hx
  exact mem_Ysc.mpr ⟨(X0_lt hx).le, t, hx⟩

theorem Lset_lt {t x : ℕ} (hx : x ∈ Lset t) : x < Pb t := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hle, s, hs⟩ := mem_Ysc.mp h1
  rcases lt_trichotomy s t with h | h | h
  · have h3 : x < Nn s := X0_lt hs
    have := Nn_le_Pb h
    omega
  · subst h; exact absurd hs h2
  · have := X0_scale_gt h hs
    omega

theorem Lset_card_le (t : ℕ) : (Lset t).card ≤ Pb t := by
  have h : Lset t ⊆ Finset.range (Pb t) := fun x hx => Finset.mem_range.mpr (Lset_lt hx)
  simpa using Finset.card_le_card h

theorem Lset_sum_lt (t : ℕ) : ∑ l ∈ Lset t, l < 53 * Wd t := by
  have h1 : ∑ l ∈ Lset t, l ≤ (Lset t).card * Pb t := by
    calc ∑ l ∈ Lset t, l ≤ ∑ _l ∈ Lset t, Pb t := Finset.sum_le_sum (fun l hl => (Lset_lt hl).le)
      _ = (Lset t).card * Pb t := by simp
  have h2 : (Lset t).card * Pb t ≤ Pb t * Pb t := Nat.mul_le_mul_right _ (Lset_card_le t)
  have := Pb_sq_lt t
  omega

theorem Ysc_eq (t : ℕ) : Ysc t = Lset t ∪ X0 (Wd t) := by
  unfold Lset
  rw [Finset.sdiff_union_of_subset (X0_sub_Ysc t)]

/-- **The infinite ground set after the greedy pass**: `x ∈ Ainf ↔ Keep (Ysc x) x`. -/
def Ainf : Set ℕ := {x | Keep (Ysc x) x}

theorem mem_Ainf_iff {t x : ℕ} (hx : x ≤ Nn t) : x ∈ Ainf ↔ Keep (Ysc t) x := by
  show Keep (Ysc x) x ↔ Keep (Ysc t) x
  apply keep_iff_of_agree
  intro y hy
  have hxx : x ≤ Nn x := (lt_Nn x).le
  simp only [mem_Ysc]
  constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, h⟩

theorem Ag_eq (t : ℕ) : Ag (Lset t) (Wd t) = greedyBelow (Ysc t) (Nn t + 1) := by
  have h : Nn t + 1 = 420 * Wd t + 1 := rfl
  rw [h]; unfold Ag; rw [← Ysc_eq]

theorem mem_Ag_iff {t x : ℕ} : x ∈ Ag (Lset t) (Wd t) ↔ x < Nn t ∧ x ∈ Ainf := by
  constructor
  · intro hx
    have h1 : x < 420 * Wd t := Ag_lt' (Lset_sum_lt t) hx
    rw [Ag_eq, mem_greedyBelow] at hx
    exact ⟨h1, (mem_Ainf_iff (by omega)).mpr hx.2⟩
  · rintro ⟨h1, h2⟩
    rw [Ag_eq, mem_greedyBelow]
    exact ⟨by omega, (mem_Ainf_iff h1.le).mp h2⟩

theorem Ag_card_lower (t : ℕ) : 2324616 * qseq t ≤ (Ag (Lset t) (Wd t)).card + Ebd (Pb t) :=
  main_count_aug (L := Lset t) (qseq_pos t) (Lset_sum_lt t) (Lset_card_le t)

theorem Ainf_pos {x : ℕ} (hx : x ∈ Ainf) : 0 < x := (show Keep (Ysc x) x from hx).2.1

theorem Ag_sub_range {n t : ℕ} (hcon : ∀ b ∈ Ainf, b ≤ n) :
    Ag (Lset t) (Wd t) ⊆ Finset.range (n + 1) := by
  intro x hx
  have h0 := mem_Ag_iff.mp hx
  have := hcon x h0.2
  exact Finset.mem_range.mpr (by omega)

theorem Ainf_infinite : Ainf.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  by_contra hcon
  push_neg at hcon
  have h1 := Finset.card_le_card (Ag_sub_range (t := n + 1) hcon)
  rw [Finset.card_range] at h1
  have h2 := Ag_card_lower (n + 1)
  have h3 := Pb_Ebd_le (t := n + 1) (by omega)
  have h4 := lt_qseq (n + 1)
  have h5 : Ebd (Pb (n + 1)) ≤ (n + 1) * Ebd (Pb (n + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-! ## 4. The sequence, its sum-of-consecutive-free property, and its upper density -/

/-- the increasing enumeration of `Ainf` -/
noncomputable def aseq : ℕ → ℕ := Nat.nth (fun x => x ∈ Ainf)

theorem aseq_strictMono : StrictMono aseq := Nat.nth_strictMono Ainf_infinite

theorem aseq_mem (n : ℕ) : aseq n ∈ Ainf := Nat.nth_mem_of_infinite Ainf_infinite n

theorem aseq_pos (n : ℕ) : 1 ≤ aseq n := Ainf_pos (aseq_mem n)

theorem range_aseq : Set.range aseq = Ainf := Nat.range_nth_of_infinite Ainf_infinite

theorem mem_Ag_aseq {t i : ℕ} (hi : aseq i < Nn t) : aseq i ∈ Ag (Lset t) (Wd t) :=
  mem_Ag_iff.mpr ⟨hi, aseq_mem i⟩

theorem aseq_scf : SumOfConsecutiveFree aseq := by
  intro i j k hjk hki hEq
  have hmono := aseq_strictMono
  rcases Nat.eq_or_lt_of_le hjk with hjk' | hjk'
  · subst hjk'
    rw [Finset.Icc_self, Finset.sum_singleton] at hEq
    have := hmono.injective hEq
    omega
  · have hlt : aseq i < Nn (aseq i) := lt_Nn _
    have hcsf := (Ag_sub_csf (Lset_sum_lt (aseq i))).2
    have hwin : Finset.Icc (aseq j) (aseq k) ∩ Ag (Lset (aseq i)) (Wd (aseq i)) =
        (Finset.Icc j k).image aseq := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 : y ∈ Ainf := (mem_Ag_iff.mp h3).2
        rw [← range_aseq] at h4
        obtain ⟨l, rfl⟩ := h4
        exact ⟨l, ⟨hmono.le_iff_le.mp h1, hmono.le_iff_le.mp h2⟩, rfl⟩
      · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
        have h3 : aseq l < aseq i := hmono (by omega)
        exact ⟨⟨hmono.monotone h1, hmono.monotone h2⟩, mem_Ag_aseq (by omega)⟩
    have hcard : 2 ≤ (Finset.Icc (aseq j) (aseq k) ∩ Ag (Lset (aseq i)) (Wd (aseq i))).card := by
      rw [hwin, Finset.card_image_of_injective _ hmono.injective, Nat.card_Icc]
      omega
    have hsum : ∑ a ∈ Finset.Icc (aseq j) (aseq k) ∩ Ag (Lset (aseq i)) (Wd (aseq i)), a = aseq i := by
      rw [hwin, Finset.sum_image (fun x _ y _ h => hmono.injective h)]
      exact hEq.symm
    have hmem : (∑ a ∈ Finset.Icc (aseq j) (aseq k) ∩ Ag (Lset (aseq i)) (Wd (aseq i)), a) ∈
        Ag (Lset (aseq i)) (Wd (aseq i)) := by
      rw [hsum]; exact mem_Ag_aseq hlt
    exact hcsf _ _ hcard hmem

theorem partialDensity_le_one (S : Set ℕ) (b : ℕ) : partialDensity S Set.univ b ≤ 1 := by
  unfold partialDensity
  have hfin : (Set.univ ∩ Set.Iio b : Set ℕ).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
  have h : ((S ∩ Set.univ) ∩ Set.Iio b : Set ℕ).ncard ≤ (Set.univ ∩ Set.Iio b : Set ℕ).ncard :=
    Set.ncard_le_ncard (fun x hx => ⟨Set.mem_univ x, hx.2⟩) hfin
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem partialDensity_aseq (t : ℕ) :
    partialDensity (Set.range aseq) Set.univ (Nn t) =
      ((Ag (Lset t) (Wd t)).card : ℝ) / (Nn t : ℝ) := by
  unfold partialDensity
  have h1 : ((Set.range aseq ∩ Set.univ) ∩ Set.Iio (Nn t) : Set ℕ) = ↑(Ag (Lset t) (Wd t)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe, range_aseq]
    rw [mem_Ag_iff]
    exact and_comm
  have h2 : (Set.univ ∩ Set.Iio (Nn t) : Set ℕ) = ↑(Finset.range (Nn t)) := by
    ext x; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem partialDensity_ge (t : ℕ) (ht : 1 ≤ t) :
    (13837 / 25200 : ℝ) - 1 / (4233600 * (t : ℝ)) ≤ partialDensity (Set.range aseq) Set.univ (Nn t) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hq0 : (0 : ℝ) < qseq t := by exact_mod_cast qseq_pos t
  have hE : (Ebd (Pb t) : ℝ) * t ≤ qseq t := by
    have := Pb_Ebd_le ht
    rw [mul_comm] at this
    exact_mod_cast this
  have hlow : (2324616 : ℝ) * qseq t ≤ (Ag (Lset t) (Wd t)).card + Ebd (Pb t) := by
    exact_mod_cast Ag_card_lower t
  have hN : (Nn t : ℝ) = 4233600 * qseq t := by exact_mod_cast Nn_eq t
  rw [partialDensity_aseq, hN, le_div_iff₀ (by positivity)]
  have e : (13837 / 25200 - 1 / (4233600 * (t : ℝ))) * (4233600 * (qseq t : ℝ)) =
      2324616 * (qseq t : ℝ) - qseq t / t := by
    field_simp
    ring
  rw [e]
  have : (Ebd (Pb t) : ℝ) ≤ qseq t / t := by rw [le_div_iff₀ ht0]; exact hE
  linarith

/-- **Main theorem.**  There is an infinite strictly increasing sequence of positive integers, none
the sum of consecutive earlier terms (upstream `Erdos839.SumOfConsecutiveFree`), whose range has upper
density at least `13837/25200` (`> 19/36`, Freud). -/
theorem erdos839_upper_density_13837_25200 :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ SumOfConsecutiveFree a ∧
      (13837 / 25200 : ℝ) ≤ upperDensity (Set.range a) := by
  refine ⟨aseq, aseq_pos, aseq_strictMono, aseq_scf, ?_⟩
  unfold upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfreq : ∃ᶠ b in Filter.atTop,
      (13837 / 25200 : ℝ) - ε ≤ partialDensity (Set.range aseq) Set.univ b := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
    set t := max (max a T) 1 with ht
    have ht1 : 1 ≤ t := le_max_right _ _
    have hta : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have htT : T ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨Nn t, le_trans hta (lt_Nn t).le, ?_⟩
    have h1 := partialDensity_ge t ht1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have htT' : (T : ℝ) ≤ t := by exact_mod_cast htT
    have h2 : 1 < (t : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hT
      nlinarith
    have h3 : 1 / (4233600 * (t : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun b : ℕ => partialDensity (Set.range aseq) Set.univ b) :=
    Filter.isBoundedUnder_of ⟨1, fun b => partialDensity_le_one _ b⟩
  have := Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

/-- Freud's `19/36` is exceeded. -/
theorem erdos839_exceeds_freud :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ SumOfConsecutiveFree a ∧
      (19 / 36 : ℝ) < upperDensity (Set.range a) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := erdos839_upper_density_13837_25200
  exact ⟨a, h1, h2, h3, lt_of_lt_of_le (by norm_num) h4⟩

end Global

end Erdos839Night
