import Mathlib
import Erdos.Proofs.P0839
import Erdos.Proofs.P0867Gen

/-! # Erdos 839 - the table-generic form: infinite sum-of-consecutive-free sequences of upper density `D/(2 H P)`

`Erdos.Proofs.P0839` glues the single-scale `#867` construction for ONE hard-coded table (`G = 420`, `Q = 24`,
density `13837/25200`) at rapidly growing scales under one greedy pass.  This module is the same proof with the
table as DATA: for every `Erdos867Gen.Params` instance `T` (the table-parametric `#867` setup of `Erdos.Proofs.P0867Gen`)
and the two certificate numbers `S1 = ∑ |E_c|`, `S2 = ∑_{k ≥ H} |F_k|`, it produces an infinite strictly increasing
sequence of positive integers, none the sum of consecutive earlier terms (upstream `Erdos839.SumOfConsecutiveFree`,
copied verbatim in `Erdos.Proofs.P0839`), whose range has upper density at least `D / (2 H P)`
(`D + S2 = m S1 + H P`, `P = Q m`) - the main theorem `erdos839_gen`.

Reused unchanged from `Erdos.Proofs.P0839` (namespace `Erdos839Night`): the verbatim upstream definitions
`SumOfConsecutiveFree`, `upperDensity`, `partialDensity`, the greedy-scan lemma `keep_iff_of_agree`, and
`partialDensity_le_one`.  Reused from `Erdos.Proofs.P0867Gen`: `Params` and the table-generic window facts
(`win_facts`, `pure_of_noDefect`, `pure_window_not_in_Xem`, `Explained`, `ExplSet_card`, `X0_card`, `card_le_markers_gen`,
`card_M1_le'`, `card_M2_le`).  New here, as in P0839 but generic in `T`: the single-scale count in the presence of an
arbitrary set `L` of lower-scale elements (`Ag`, `rejected_low`, `rejected_high`, `bad_le`, `bad_total`, `count_D`), the
scales (`qseq`, `Wd`, `Nn`, ...), the infinite ground set `Ainf`, the sequence `aseq` and its upper density.

The grid numerals of P0839 become: `53, 210, 420 → c0, H, 2H`; `7, 8, 64 → J, J+1, (J+1)²`; the level count `3 → L+1`;
`10080 → P`; `4233600 → 2 H P`; `2324616 → D`.  Blueprint and honesty notes: `problems/0839/README.md`. -/

namespace Erdos839Gen
open Finset Erdos867Gen
open Erdos867Night (ConsecutiveSumFree greedyBelow Keep mem_greedyBelow greedy_csf greedy_rejected IsSucc WinOf M1)
open Erdos839Night (SumOfConsecutiveFree upperDensity partialDensity keep_iff_of_agree partialDensity_le_one)

/-! ## 2. One scale in the presence of lower scales

`L` is the (finite) set of ground-set elements of the lower scales; the only hypothesis is `∑ L < c0 w`.
`Ag T L w` is the greedy set of `L ∪ X_0(w)` below `2 H w + 1`. -/

section Core
variable (T : Params)

/-- the greedy set of the gluing step -/
noncomputable def Ag (L : Finset ℕ) (w : ℕ) : Finset ℕ := greedyBelow (L ∪ T.X0 w) (2 * (T.H * w) + 1)

theorem L_lt {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) {l : ℕ} (hl : l ∈ L) : l < T.c0 * w :=
  lt_of_le_of_lt (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hl) hL

theorem Y_bound {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) :
    ∀ x ∈ L ∪ T.X0 w, x ≤ 2 * (T.H * w) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · have h1 := L_lt T hL h
    have h2 : T.c0 * w ≤ T.H * w := Nat.mul_le_mul_right w T.hcH
    omega
  · exact T.X0_bounds w x h

theorem Ag_sub_csf {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) :
    Ag T L w ⊆ L ∪ T.X0 w ∧ ConsecutiveSumFree (Ag T L w) :=
  greedy_csf (L ∪ T.X0 w) (2 * (T.H * w)) (Y_bound T hL)

theorem Ag_low {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) {a : ℕ} (ha : a ∈ Ag T L w)
    (h : a < T.c0 * w) : a ∈ L := by
  have := (Ag_sub_csf T hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · exact h1
  · have := T.X0_lo h1; omega

theorem Ag_high {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) {a : ℕ} (ha : a ∈ Ag T L w)
    (h : T.c0 * w ≤ a) : a ∈ T.X0 w := by
  have := (Ag_sub_csf T hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · have := L_lt T hL h1; omega
  · exact h1

theorem Ag_lt' {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) {a : ℕ} (ha : a ∈ Ag T L w) :
    a < 2 * (T.H * w) := by
  have := (Ag_sub_csf T hL).1 ha
  rcases Finset.mem_union.mp this with h1 | h1
  · have h2 := L_lt T hL h1
    have h3 : T.c0 * w ≤ T.H * w := Nat.mul_le_mul_right w T.hcH
    omega
  · exact T.X0_lt h1

/-- the largest element of `Ag T L w` below `c0 w` (the boundary between lower scales and `X_0(w)`) -/
noncomputable def bmark (L : Finset ℕ) (w : ℕ) : ℕ :=
  ((Ag T L w).filter (fun a => a < T.c0 * w)).sup id

/-- A window of `Ag T L w` containing an element below `c0 w` (so an element of `L`) and summing to an element
of `X_0(w)` passes through the boundary marker `bmark`, and has at most `|L| + J` elements. -/
theorem rejected_low {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) {u : ℕ} (hu : L.card ≤ u)
    {m n y : ℕ} (hy : y ∈ T.X0 w) (_hcard : 2 ≤ (Finset.Icc m n ∩ Ag T L w).card)
    (hsum : ∑ a ∈ Finset.Icc m n ∩ Ag T L w, a = y)
    (hex : ∃ a ∈ Finset.Icc m n ∩ Ag T L w, a < T.c0 * w) :
    ∃ j, j < u + (T.J + 1) ∧ ∃ p, p < u + (T.J + 1) ∧ WinOf (Ag T L w) y (bmark T L w) j p := by
  classical
  have hy53 : T.c0 * w ≤ y := T.X0_lo hy
  set A := Ag T L w with hA
  set W := Finset.Icc m n ∩ A with hW
  have hWA : W ⊆ A := Finset.inter_subset_right
  set Wl := W.filter (fun a => a < T.c0 * w) with hWl
  set Wh := W.filter (fun a => ¬ a < T.c0 * w) with hWh
  have hWl_sub : Wl ⊆ L := by
    intro a ha
    obtain ⟨haW, hlt⟩ := Finset.mem_filter.mp ha
    exact Ag_low T hL (hWA haW) hlt
  have hWl_card : Wl.card ≤ L.card := Finset.card_le_card hWl_sub
  have hsplit : Wl.card + Wh.card = W.card := Finset.card_filter_add_card_filter_not _
  have hWh_sum : ∑ a ∈ Wh, a ≤ y := by
    rw [← hsum]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hWh_card : Wh.card ≤ T.J := by
    have h1 := Finset.card_nsmul_le_sum Wh (fun a => a) (T.c0 * w) (fun a ha => by
      have := (Finset.mem_filter.mp ha).2; show T.c0 * w ≤ a; omega)
    simp only [smul_eq_mul] at h1
    have hy420 : y < 2 * (T.H * w) := T.X0_lt hy
    have h2 : 2 * (T.H * w) ≤ (T.J + 1) * (T.c0 * w) := by
      have := Nat.mul_le_mul_right w T.hJ
      calc 2 * (T.H * w) = 2 * T.H * w := by ring
        _ ≤ (T.J + 1) * T.c0 * w := this
        _ = (T.J + 1) * (T.c0 * w) := by ring
    have h3 : Wh.card * (T.c0 * w) < (T.J + 1) * (T.c0 * w) := by omega
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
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
  obtain ⟨a0, ha0W, ha0lt⟩ : ∃ a ∈ W, a < T.c0 * w := hex
  obtain ⟨v, hv⟩ := hWh_ne
  obtain ⟨hvW, hv53⟩ := Finset.mem_filter.mp hv
  have hv53' : T.c0 * w ≤ v := by omega
  have hne : (A.filter (fun a => a < T.c0 * w)).Nonempty :=
    ⟨a0, Finset.mem_filter.mpr ⟨hWA ha0W, ha0lt⟩⟩
  have hb_mem : bmark T L w ∈ A.filter (fun a => a < T.c0 * w) := by
    obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne id
    unfold bmark
    rw [hbeq]
    exact hb
  have hb_le : ∀ a ∈ A.filter (fun a => a < T.c0 * w), a ≤ bmark T L w := fun a ha =>
    Finset.le_sup (f := id) ha
  obtain ⟨hbA, hblt⟩ := Finset.mem_filter.mp hb_mem
  have ha0b : a0 ≤ bmark T L w := hb_le a0 (Finset.mem_filter.mpr ⟨hWA ha0W, ha0lt⟩)
  have ha0m := (Finset.mem_Icc.mp (Finset.mem_inter.mp ha0W).1)
  have hvn := (Finset.mem_Icc.mp (Finset.mem_inter.mp hvW).1)
  have hbW : bmark T L w ∈ W :=
    Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbA⟩
  have hp_sub : W.filter (· < bmark T L w) ⊆ Wl := by
    intro x hx
    obtain ⟨hxW, hxb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxW, by omega⟩
  refine ⟨W.card, by omega, (W.filter (· < bmark T L w)).card, ?_, m, n, hbW, rfl, rfl, hsum⟩
  have := Finset.card_le_card hp_sub
  omega

/-- **Lemma 4 for a window all of whose elements are `≥ c0 w`** (the old `rejected_cases`): such a window has
a defect pair, or is a pure window in an emitter cell, in which case its sum is an explained top element. -/
theorem rejected_high {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w) {m n y : ℕ}
    (hy : y ∈ T.X0 w) (hcard : 2 ≤ (Finset.Icc m n ∩ Ag T L w).card)
    (hsum : ∑ u ∈ Finset.Icc m n ∩ Ag T L w, u = y)
    (hhigh : ∀ u ∈ Finset.Icc m n ∩ Ag T L w, T.c0 * w ≤ u) :
    (∃ a ∈ Finset.Icc m n ∩ Ag T L w, ∃ a' ∈ Finset.Icc m n ∩ Ag T L w,
        DefectPair T.H w (Ag T L w) (T.X0 w) a a') ∨ (y ∉ T.Xem w ∧ T.Explained w y) := by
  by_cases hdef : ∃ a ∈ Finset.Icc m n ∩ Ag T L w, ∃ a' ∈ Finset.Icc m n ∩ Ag T L w,
      DefectPair T.H w (Ag T L w) (T.X0 w) a a'
  · exact Or.inl hdef
  right
  push_neg at hdef
  set A := Ag T L w with hAdef
  set W := Finset.Icc m n ∩ A with hW
  have hWA : W ⊆ A := Finset.inter_subset_right
  have hWX : W ⊆ T.X0 w := fun u hu => Ag_high T hL (hWA hu) (hhigh u hu)
  obtain ⟨hc7, hpair, hlow⟩ := win_facts T.hJ (A := W) (X := W) (Finset.Subset.refl W) hhigh
    (Finset.Subset.refl W) hsum (T.X0_lt hy) hcard
  have hconv : ∀ u ∈ A, ∀ v ∈ W, ∀ v' ∈ W, v ≤ u → u ≤ v' → u ∈ W := by
    intro u hu v hv v' hv' h1 h2
    have hv1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv).1)
    have hv2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv').1)
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu⟩
  obtain ⟨hA, hB⟩ := pure_of_noDefect (A := A) (X := T.X0 w) hw W hWA hconv hlow hdef
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  set a₀ := W.min' hne with ha₀def
  set b₀ := W.max' hne with hb₀def
  have ha₀ : a₀ ∈ W := Finset.min'_mem W hne
  have hb₀ : b₀ ∈ W := Finset.max'_mem W hne
  have hab : a₀ < b₀ := Finset.min'_lt_max'_of_card W (by omega)
  have ha₀low : a₀ < T.H * w := hlow a₀ ha₀ b₀ hb₀ hab
  have ha₀X : T.c0 * w ≤ a₀ := hhigh a₀ ha₀
  set c := a₀ / w with hc
  have hc1 : T.c0 ≤ c := (Nat.le_div_iff_mul_le hw).mpr ha₀X
  have hc2 : c < T.H := (Nat.div_lt_iff_lt_mul hw).mpr ha₀low
  have hcellW : ∀ v ∈ W, c * w ≤ v ∧ v < (c + 1) * w := by
    intro v hv
    have hvc : v / w = c := (hA a₀ ha₀ v hv).symm
    exact ⟨(Nat.le_div_iff_mul_le hw).mp (le_of_eq hvc.symm),
      (Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩
  have hset : Finset.Icc a₀ b₀ ∩ T.X0 w = W := by
    ext z
    constructor
    · intro hz
      exact hB z (Finset.mem_inter.mp hz).2 a₀ ha₀ b₀ hb₀
        (Finset.mem_Icc.mp (Finset.mem_inter.mp hz).1).1
        (Finset.mem_Icc.mp (Finset.mem_inter.mp hz).1).2
    · intro hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le W z hz, Finset.le_max' W z hz⟩,
        hWX hz⟩
  have hcard' : (Finset.Icc a₀ b₀ ∩ T.X0 w).card = W.card := by rw [hset]
  have hcell' : ∀ z ∈ Finset.Icc a₀ b₀ ∩ T.X0 w, c * w ≤ z ∧ z < (c + 1) * w := by
    rw [hset]; exact hcellW
  have hnot := T.pure_window_not_in_Xem (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀) hw hc1 hc2
    hcard hc7 hcard' hcell'
  obtain ⟨hlo', hhi', hmem⟩ := T.pure_window_X0 (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀)
    hw hc1 hc2 hcard hcard' hcell'
  rw [hset, hsum] at hnot hlo' hhi' hmem
  have hlen : 0 < (T.E c).length := by
    have h1 := hcellW a₀ ha₀
    exact List.length_pos_of_mem ((T.X0_on_cell hc1 hc2 h1.1 h1.2).mp (hWX ha₀))
  have e : y / w / W.card = c := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le
    · have : c * (w * W.card) = W.card * (c * w) := by ring
      omega
    · have : (c + 1) * (w * W.card) = W.card * ((c + 1) * w) := by ring
      omega
  refine ⟨hnot, T.X0_top_of_not_Xem hy hnot, W.card, hcard, hc7, ?_, ?_⟩
  · rw [e]; exact hlen
  · rw [e]; exact hmem

/-- A rejected, unexplained `y` whose window is high is the sum of a window of size `≤ J` through a marker. -/
theorem rejected_marker_high {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w)
    {m n y : ℕ} (hy : y ∈ T.X0 w) (hcard : 2 ≤ (Finset.Icc m n ∩ Ag T L w).card)
    (hsum : ∑ u ∈ Finset.Icc m n ∩ Ag T L w, u = y)
    (hhigh : ∀ u ∈ Finset.Icc m n ∩ Ag T L w, T.c0 * w ≤ u) (hne : ¬ T.Explained w y) :
    ∃ a ∈ Ag T L w, ∃ a', IsSucc (Ag T L w) a a' ∧
      (a / w < a' / w ∨ ∃ y' ∈ T.X0 w, y' ∉ Ag T L w ∧ y' < T.H * w ∧ a < y' ∧ y' < a' ∧
        y' + T.c0 * w < y) ∧
      ∃ j, j < T.J + 1 ∧ ∃ p, p < T.J + 1 ∧ WinOf (Ag T L w) y a j p := by
  rcases rejected_high T hL hw hy hcard hsum hhigh with ⟨a, haW, a', ha'W, hdp⟩ | ⟨_, hexp⟩
  swap
  · exact absurd hexp hne
  have hWA : Finset.Icc m n ∩ Ag T L w ⊆ Ag T L w := Finset.inter_subset_right
  obtain ⟨hc7, hpair, _⟩ := win_facts T.hJ (A := Finset.Icc m n ∩ Ag T L w)
    (X := Finset.Icc m n ∩ Ag T L w) (Finset.Subset.refl _) hhigh (Finset.Subset.refl _) hsum
    (T.X0_lt hy) hcard
  have haA : a ∈ Ag T L w := (Finset.mem_inter.mp haW).2
  obtain ⟨hsucc, hT⟩ := hdp
  refine ⟨a, haA, a', hsucc, ?_, (Finset.Icc m n ∩ Ag T L w).card, by omega,
    ((Finset.Icc m n ∩ Ag T L w).filter (· < a)).card,
    lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega), m, n, haW, rfl, rfl, hsum⟩
  rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a'⟩
  · exact Or.inl h
  · right
    refine ⟨y', hy'X, hy'A, hy'210, hay', hy'a', ?_⟩
    have h1 := hpair a haW a' ha'W (by have := hsucc.2.2.1; omega)
    have h2 := hhigh a haW
    omega

/-- the level bounds: `levA B bb G 0 = 0`, `levA B bb G (i+1) = B + bb (G + levA B bb G i)` -/
def levA (B bb G : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => B + bb * (G + levA B bb G i)

open Classical in
/-- **The recursion.**  The rejected, unexplained elements of `X_0(w)` below `t` number at most
`(u+J+1)² + (J+1)² (2H + |Rej(t - c0 w)|)`, where `u ≥ |L|`. -/
theorem bad_le {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w) {u : ℕ}
    (hu : L.card ≤ u) (t : ℕ) :
    ((T.X0 w).filter (fun y => y ∉ Ag T L w ∧ y < t ∧ ¬ T.Explained w y)).card ≤
      (u + (T.J + 1)) * (u + (T.J + 1)) +
        (T.J + 1) * (T.J + 1) * (2 * T.H + (Rej T.H w (Ag T L w) (T.X0 w) (t - T.c0 * w)).card) := by
  classical
  set A := Ag T L w with hAdef
  set S := (T.X0 w).filter (fun y => y ∉ A ∧ y < t ∧ ¬ T.Explained w y) with hS
  set S1 := S.filter (fun y => ∃ m n, 2 ≤ (Finset.Icc m n ∩ A).card ∧
    ∑ a ∈ Finset.Icc m n ∩ A, a = y ∧ ∃ a ∈ Finset.Icc m n ∩ A, a < T.c0 * w) with hS1
  set S2 := S.filter (fun y => ¬ ∃ m n, 2 ≤ (Finset.Icc m n ∩ A).card ∧
    ∑ a ∈ Finset.Icc m n ∩ A, a = y ∧ ∃ a ∈ Finset.Icc m n ∩ A, a < T.c0 * w) with hS2
  have hSS : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have h1 : S1.card ≤ (u + (T.J + 1)) * (u + (T.J + 1)) * ({bmark T L w} : Finset ℕ).card := by
    apply card_le_markers_gen
    intro y hy
    obtain ⟨hyS, m, n, hcard, hsum, hex⟩ := Finset.mem_filter.mp hy
    have hyX := (Finset.mem_filter.mp hyS).1
    obtain ⟨j, hj, p, hp, hwin⟩ := rejected_low T hL hu hyX hcard hsum hex
    exact ⟨bmark T L w, Finset.mem_singleton_self _, j, hj, p, hp, hwin⟩
  have h2 : S2.card ≤ (T.J + 1) * (T.J + 1) *
      (M1 w A ∪ M2 T.H w A (T.X0 w) (t - T.c0 * w)).card := by
    apply card_le_markers_gen
    intro y hy
    obtain ⟨hyS, hnot⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyX, hyA, hyt, hexp⟩ := Finset.mem_filter.mp hyS
    have hy0 : 0 < y := lt_of_lt_of_le (Nat.mul_pos T.hc0 hw) (T.X0_lo hyX)
    obtain ⟨m, n, hn, hcard, hsum⟩ := greedy_rejected (L ∪ T.X0 w) (2 * (T.H * w))
      (Finset.mem_union_right _ hyX) hy0 (T.X0_bounds w y hyX) hyA
    have hcard : 2 ≤ (Finset.Icc m n ∩ A).card := hcard
    have hsum : ∑ a ∈ Finset.Icc m n ∩ A, a = y := hsum
    have hhigh : ∀ a ∈ Finset.Icc m n ∩ A, T.c0 * w ≤ a := by
      intro a ha
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨m, n, hcard, hsum, a, ha, hlt⟩
    obtain ⟨a, haA, a', hsucc, hT, j, hj, p, hp, hwin⟩ :=
      rejected_marker_high T hL hw hyX hcard hsum hhigh hexp
    refine ⟨a, ?_, j, hj, p, hp, hwin⟩
    rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a', hy'y⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, y', hy'X, hy'A,
        by omega, hy'210, hay', hy'a'⟩)
  have hu1 := Finset.card_union_le (M1 w A) (M2 T.H w A (T.X0 w) (t - T.c0 * w))
  have hM1 : (M1 w A).card ≤ 2 * T.H :=
    card_M1_le' hw (fun a ha => by have := Ag_lt' T hL ha; rw [Nat.mul_assoc]; exact this)
  have hM2 := card_M2_le (H := T.H) (w := w) (t := t - T.c0 * w) (A := A) (X := T.X0 w)
  rw [Finset.card_singleton] at h1
  have h3 : (T.J + 1) * (T.J + 1) * (M1 w A ∪ M2 T.H w A (T.X0 w) (t - T.c0 * w)).card ≤
      (T.J + 1) * (T.J + 1) * (2 * T.H + (Rej T.H w A (T.X0 w) (t - T.c0 * w)).card) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

open Classical in
theorem rej_rec_aug {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w) {u : ℕ}
    (hu : L.card ≤ u) (t : ℕ) :
    (Rej T.H w (Ag T L w) (T.X0 w) t).card ≤
      (u + (T.J + 1)) * (u + (T.J + 1)) +
        (T.J + 1) * (T.J + 1) * (2 * T.H + (Rej T.H w (Ag T L w) (T.X0 w) (t - T.c0 * w)).card) := by
  refine le_trans (Finset.card_le_card ?_) (bad_le T hL hw hu t)
  intro y hy
  obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyX, hyA, hyt, fun h => by have := h.1; omega⟩

theorem rej_level_aug {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w) {u : ℕ}
    (hu : L.card ≤ u) :
    ∀ i : ℕ, (Rej T.H w (Ag T L w) (T.X0 w) ((1 + i) * (T.c0 * w))).card ≤
      levA ((u + (T.J + 1)) * (u + (T.J + 1))) ((T.J + 1) * (T.J + 1)) (2 * T.H) i := by
  intro i
  induction i with
  | zero =>
    simp only [levA, Nat.le_zero, Finset.card_eq_zero]
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    have := T.X0_lo hyX
    have e : (1 + 0) * (T.c0 * w) = T.c0 * w := by ring
    omega
  | succ i ih =>
    have h := rej_rec_aug T hL hw hu ((1 + (i + 1)) * (T.c0 * w))
    have e : (1 + (i + 1)) * (T.c0 * w) - T.c0 * w = (1 + i) * (T.c0 * w) := by
      have : (1 + (i + 1)) * (T.c0 * w) = (1 + i) * (T.c0 * w) + T.c0 * w := by ring
      omega
    rw [e] at h
    simp only [levA]
    calc _ ≤ _ := h
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- the total error at one scale, as a function of `u ≥ |L|` -/
def Ebd (u : ℕ) : ℕ :=
  (u + (T.J + 1)) * (u + (T.J + 1)) +
    (T.J + 1) * (T.J + 1) *
      (2 * T.H + levA ((u + (T.J + 1)) * (u + (T.J + 1))) ((T.J + 1) * (T.J + 1)) (2 * T.H) (T.L + 1))

open Classical in
/-- The rejected, non-explained elements of `X_0(w)`: at most `Ebd T u`. -/
theorem bad_total {L : Finset ℕ} {w : ℕ} (hL : ∑ l ∈ L, l < T.c0 * w) (hw : 0 < w) {u : ℕ}
    (hu : L.card ≤ u) :
    ((T.X0 w).filter (fun y => y ∉ Ag T L w ∧ ¬ T.Explained w y)).card ≤ Ebd T u := by
  classical
  have h1 := bad_le T hL hw hu (2 * (T.H * w))
  have hHw : T.H * w ≤ (1 + (T.L + 1)) * (T.c0 * w) := by
    have := Nat.mul_le_mul_right w T.hL
    calc T.H * w ≤ (2 + T.L) * T.c0 * w := this
      _ = (1 + (T.L + 1)) * (T.c0 * w) := by ring
  have h2 : (Rej T.H w (Ag T L w) (T.X0 w) (2 * (T.H * w) - T.c0 * w)).card ≤
      levA ((u + (T.J + 1)) * (u + (T.J + 1))) ((T.J + 1) * (T.J + 1)) (2 * T.H) (T.L + 1) := by
    refine le_trans (Finset.card_le_card ?_) (rej_level_aug T hL hw hu (T.L + 1))
    intro y hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyX, hyA, by omega, hy210⟩
  have h3 : ((T.X0 w).filter (fun y => y ∉ Ag T L w ∧ ¬ T.Explained w y)).card ≤
      ((T.X0 w).filter (fun y => y ∉ Ag T L w ∧ y < 2 * (T.H * w) ∧ ¬ T.Explained w y)).card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyX, hyA, hne⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyX, hyA, T.X0_lt hyX, hne⟩
  have h4 : (T.J + 1) * (T.J + 1) *
      (2 * T.H + (Rej T.H w (Ag T L w) (T.X0 w) (2 * (T.H * w) - T.c0 * w)).card) ≤
      (T.J + 1) * (T.J + 1) *
        (2 * T.H + levA ((u + (T.J + 1)) * (u + (T.J + 1))) ((T.J + 1) * (T.J + 1)) (2 * T.H) (T.L + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold Ebd
  omega

open Classical in
theorem rej_subset_aug {L : Finset ℕ} {w : ℕ} :
    T.X0 w \ Ag T L w ⊆ (T.X0 w).filter (fun y => y ∉ Ag T L w ∧ ¬ T.Explained w y) ∪ T.ExplSet w := by
  intro x hx
  obtain ⟨hxX, hxA⟩ := Finset.mem_sdiff.mp hx
  by_cases hE : T.Explained w x
  · apply Finset.mem_union_right
    unfold Params.ExplSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hE.1, T.X0_lt hxX⟩, hE⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX, hxA, hE⟩)

open Classical in
/-- **The counting theorem at one scale.**  If `|L| ≤ u`, `∑ L < c0 w`, `w = P q`, `P = Q m` and
`D + S2 = m S1 + H P`, then `q D ≤ |Ag T L w| + Ebd T u`. -/
theorem count_D {q S1 S2 D m : ℕ} (hm : T.P = T.Q * m)
    (hS1 : ∑ c ∈ Finset.Ico T.c0 T.H, (T.E c).toFinset.card = S1)
    (hS2 : ∑ k ∈ Finset.Ico T.H (2 * T.H), T.FcntB k = S2)
    (hD : D + S2 = m * S1 + T.H * T.P) {L : Finset ℕ} {u : ℕ} (hq : 0 < q)
    (hL : ∑ l ∈ L, l < T.c0 * (T.P * q)) (hu : L.card ≤ u) :
    q * D ≤ (Ag T L (T.P * q)).card + Ebd T u := by
  have hw0 : 0 < T.P * q := Nat.mul_pos T.hP hq
  have hQw : T.Q ∣ T.P * q := by rw [hm]; exact Dvd.dvd.mul_right (Dvd.intro m rfl) q
  have h1 := Finset.card_sdiff_add_card_inter (T.X0 (T.P * q)) (Ag T L (T.P * q))
  have h1' : (T.X0 (T.P * q) ∩ Ag T L (T.P * q)).card ≤ (Ag T L (T.P * q)).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h2 : (T.X0 (T.P * q) \ Ag T L (T.P * q)).card ≤
      ((T.X0 (T.P * q)).filter (fun y => y ∉ Ag T L (T.P * q) ∧ ¬ T.Explained (T.P * q) y)).card +
        (T.ExplSet (T.P * q)).card :=
    le_trans (Finset.card_le_card (rej_subset_aug T)) (Finset.card_union_le _ _)
  have h3 := bad_total T hL hw0 hu
  have h4 := T.ExplSet_card (q := q) (w := T.P * q) rfl hq
  have h5 : ∑ k ∈ Finset.Ico T.H (2 * T.H), T.Fcnt k = S2 := by
    rw [Finset.sum_congr rfl (fun k _ => T.Fcnt_eq k)]
    exact hS2
  rw [h5] at h4
  have h6 := T.X0_card hQw hw0
  rw [hS1] at h6
  have hwQ : T.P * q / T.Q = m * q := by
    rw [hm]
    have : T.Q * m * q = T.Q * (m * q) := by ring
    rw [this]
    exact Nat.mul_div_cancel_left (m * q) T.hQ
  rw [hwQ] at h6
  have e1 : q * (D + S2) = q * (m * S1 + T.H * T.P) := by rw [hD]
  have e2 : T.H * (T.P * q) = q * (T.H * T.P) := by ring
  have e3 : m * q * S1 = q * (m * S1) := by ring
  rw [e3, e2] at h6
  nlinarith

end Core

/-! ## 3. The scales and the infinite ground set -/

section Global
variable (T : Params)

/-- the counting hypothesis of a table: `q D ≤ |Ag T L (P q)| + Ebd T u` whenever `∑ L < c0 P q`, `|L| ≤ u`
(proved from the certificate numbers in `count_D`) -/
def Count (D : ℕ) : Prop :=
  ∀ (L : Finset ℕ) (q u : ℕ), 0 < q → ∑ l ∈ L, l < T.c0 * (T.P * q) → L.card ≤ u →
    q * D ≤ (Ag T L (T.P * q)).card + Ebd T u

/-- the period of the construction, `2 H P` (the top of the scale with `q = 1`) -/
def Mm : ℕ := 2 * T.H * T.P

theorem Mm_pos : 0 < Mm T := by
  have h1 : 0 < T.H := lt_of_lt_of_le T.hc0 T.hcH
  unfold Mm
  have := T.hP
  positivity

/-- scale parameters: `q_{t+1}` dominates `N_t`, `N_t²` and `(t+1) · Ebd(N_t)` -/
def qseq : ℕ → ℕ
  | 0 => 1
  | t + 1 =>
    Mm T * qseq t + (Mm T * qseq t) * (Mm T * qseq t) + (t + 1) * Ebd T (Mm T * qseq t) + 1

/-- scale width `w_t = P q_t` -/
def Wd (t : ℕ) : ℕ := T.P * qseq T t

/-- the top `N_t = 2 H w_t` of scale `t` -/
def Nn (t : ℕ) : ℕ := 2 * (T.H * Wd T t)

theorem Nn_eq (t : ℕ) : Nn T t = Mm T * qseq T t := by unfold Nn Wd Mm; ring

theorem qseq_succ (t : ℕ) :
    qseq T (t + 1) = Nn T t + Nn T t * Nn T t + (t + 1) * Ebd T (Nn T t) + 1 := by
  rw [Nn_eq]; rfl

theorem qseq_pos (t : ℕ) : 0 < qseq T t := by
  cases t with
  | zero => show 0 < 1; norm_num
  | succ t => rw [qseq_succ]; omega

theorem Nn_lt_q (t : ℕ) : Nn T t < qseq T (t + 1) := by rw [qseq_succ]; omega

theorem q_le_Nn (t : ℕ) : qseq T t ≤ Nn T t := by
  rw [Nn_eq]; exact Nat.le_mul_of_pos_left _ (Mm_pos T)

theorem qseq_lt_succ (t : ℕ) : qseq T t < qseq T (t + 1) :=
  lt_of_le_of_lt (q_le_Nn T t) (Nn_lt_q T t)

theorem qseq_mono : Monotone (qseq T) := monotone_nat_of_le_succ (fun t => (qseq_lt_succ T t).le)

theorem Wd_mono : Monotone (Wd T) := fun s t h => by
  unfold Wd; exact Nat.mul_le_mul_left _ (qseq_mono T h)

theorem lt_qseq (t : ℕ) : t < qseq T t := by
  induction t with
  | zero => show 0 < 1; norm_num
  | succ t ih => have := qseq_lt_succ T t; omega

theorem lt_Nn (t : ℕ) : t < Nn T t := lt_of_lt_of_le (lt_qseq T t) (q_le_Nn T t)

theorem Nn_mono : Monotone (Nn T) := fun s t h => by
  rw [Nn_eq, Nn_eq]; exact Nat.mul_le_mul_left _ (qseq_mono T h)

theorem q_le_c0Wd (t : ℕ) : qseq T t ≤ T.c0 * Wd T t :=
  le_trans (Nat.le_mul_of_pos_left _ T.hP) (Nat.le_mul_of_pos_left _ T.hc0)

theorem Nn_lt_c0Wd (t : ℕ) : Nn T t < T.c0 * Wd T (t + 1) :=
  lt_of_lt_of_le (Nn_lt_q T t) (q_le_c0Wd T (t + 1))

theorem Nn_sq_lt (t : ℕ) : Nn T t * Nn T t < T.c0 * Wd T (t + 1) := by
  have := qseq_succ T t
  have := q_le_c0Wd T (t + 1)
  omega

theorem Ebd_mul_le (t : ℕ) : (t + 1) * Ebd T (Nn T t) ≤ qseq T (t + 1) := by
  rw [qseq_succ]; omega

/-- the bound on the lower-scale elements at scale `t` -/
def Pb : ℕ → ℕ
  | 0 => 0
  | t + 1 => Nn T t

theorem Nn_le_Pb {s t : ℕ} (h : s < t) : Nn T s ≤ Pb T t := by
  cases t with
  | zero => omega
  | succ t => exact Nn_mono T (by omega)

theorem Pb_sq_lt (t : ℕ) : Pb T t * Pb T t < T.c0 * Wd T t := by
  cases t with
  | zero =>
    show 0 * 0 < T.c0 * Wd T 0
    rw [Nat.zero_mul]
    exact Nat.mul_pos T.hc0 (Nat.mul_pos T.hP (qseq_pos T 0))
  | succ t => exact Nn_sq_lt T t

theorem Pb_Ebd_le {t : ℕ} (ht : 1 ≤ t) : t * Ebd T (Pb T t) ≤ qseq T t := by
  cases t with
  | zero => omega
  | succ t => exact Ebd_mul_le T t

open Classical in
/-- the ground set up to scale `t`, truncated at `N_t` -/
noncomputable def Ysc (t : ℕ) : Finset ℕ :=
  (Finset.range (Nn T t + 1)).filter (fun x => ∃ s, x ∈ T.X0 (Wd T s))

theorem mem_Ysc {t x : ℕ} : x ∈ Ysc T t ↔ x ≤ Nn T t ∧ ∃ s, x ∈ T.X0 (Wd T s) := by
  unfold Ysc
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem X0_scale_gt {s t x : ℕ} (hst : t < s) (hx : x ∈ T.X0 (Wd T s)) : Nn T t < x := by
  have h1 := T.X0_lo hx
  have h2 : T.c0 * Wd T (t + 1) ≤ T.c0 * Wd T s :=
    Nat.mul_le_mul_left _ (Wd_mono T (show t + 1 ≤ s by omega))
  have h3 := Nn_lt_c0Wd T t
  omega

/-- the lower-scale elements at scale `t` -/
noncomputable def Lset (t : ℕ) : Finset ℕ := Ysc T t \ T.X0 (Wd T t)

theorem X0_sub_Ysc (t : ℕ) : T.X0 (Wd T t) ⊆ Ysc T t := by
  intro x hx
  exact (mem_Ysc T).mpr ⟨(T.X0_lt hx).le, t, hx⟩

theorem Lset_lt {t x : ℕ} (hx : x ∈ Lset T t) : x < Pb T t := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hle, s, hs⟩ := (mem_Ysc T).mp h1
  rcases lt_trichotomy s t with h | h | h
  · have h3 : x < Nn T s := T.X0_lt hs
    have := Nn_le_Pb T h
    omega
  · subst h; exact absurd hs h2
  · have := X0_scale_gt T h hs
    omega

theorem Lset_card_le (t : ℕ) : (Lset T t).card ≤ Pb T t := by
  have h : Lset T t ⊆ Finset.range (Pb T t) := fun x hx => Finset.mem_range.mpr (Lset_lt T hx)
  simpa using Finset.card_le_card h

theorem Lset_sum_lt (t : ℕ) : ∑ l ∈ Lset T t, l < T.c0 * Wd T t := by
  have h1 : ∑ l ∈ Lset T t, l ≤ (Lset T t).card * Pb T t := by
    calc ∑ l ∈ Lset T t, l ≤ ∑ _l ∈ Lset T t, Pb T t :=
          Finset.sum_le_sum (fun l hl => (Lset_lt T hl).le)
      _ = (Lset T t).card * Pb T t := by simp
  have h2 : (Lset T t).card * Pb T t ≤ Pb T t * Pb T t := Nat.mul_le_mul_right _ (Lset_card_le T t)
  have := Pb_sq_lt T t
  omega

theorem Ysc_eq (t : ℕ) : Ysc T t = Lset T t ∪ T.X0 (Wd T t) := by
  unfold Lset
  rw [Finset.sdiff_union_of_subset (X0_sub_Ysc T t)]

/-- **The infinite ground set after the greedy pass**: `x ∈ Ainf T ↔ Keep (Ysc T x) x`. -/
def Ainf : Set ℕ := {x | Keep (Ysc T x) x}

theorem mem_Ainf_iff {t x : ℕ} (hx : x ≤ Nn T t) : x ∈ Ainf T ↔ Keep (Ysc T t) x := by
  show Keep (Ysc T x) x ↔ Keep (Ysc T t) x
  apply keep_iff_of_agree
  intro y hy
  have hxx : x ≤ Nn T x := (lt_Nn T x).le
  simp only [mem_Ysc]
  constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, h⟩

theorem Ag_eq (t : ℕ) : Ag T (Lset T t) (Wd T t) = greedyBelow (Ysc T t) (Nn T t + 1) := by
  have h : Nn T t + 1 = 2 * (T.H * Wd T t) + 1 := rfl
  rw [h]; unfold Ag; rw [← Ysc_eq]

theorem mem_Ag_iff {t x : ℕ} : x ∈ Ag T (Lset T t) (Wd T t) ↔ x < Nn T t ∧ x ∈ Ainf T := by
  constructor
  · intro hx
    have h1 : x < Nn T t := Ag_lt' T (Lset_sum_lt T t) hx
    rw [Ag_eq, mem_greedyBelow] at hx
    exact ⟨h1, (mem_Ainf_iff T (by omega)).mpr hx.2⟩
  · rintro ⟨h1, h2⟩
    rw [Ag_eq, mem_greedyBelow]
    exact ⟨by omega, (mem_Ainf_iff T h1.le).mp h2⟩

theorem Ag_card_lower {D : ℕ} (hc : Count T D) (t : ℕ) :
    qseq T t * D ≤ (Ag T (Lset T t) (Wd T t)).card + Ebd T (Pb T t) :=
  hc (Lset T t) (qseq T t) (Pb T t) (qseq_pos T t) (Lset_sum_lt T t) (Lset_card_le T t)

theorem Ainf_pos {x : ℕ} (hx : x ∈ Ainf T) : 0 < x := (show Keep (Ysc T x) x from hx).2.1

theorem Ag_sub_range {n t : ℕ} (hcon : ∀ b ∈ Ainf T, b ≤ n) :
    Ag T (Lset T t) (Wd T t) ⊆ Finset.range (n + 1) := by
  intro x hx
  have h0 := (mem_Ag_iff T).mp hx
  have := hcon x h0.2
  exact Finset.mem_range.mpr (by omega)

theorem Ainf_infinite {D : ℕ} (hc : Count T D) (hD2 : 2 ≤ D) : (Ainf T).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  by_contra hcon
  push_neg at hcon
  have h1 := Finset.card_le_card (Ag_sub_range T (t := n + 1) hcon)
  rw [Finset.card_range] at h1
  have h2 := Ag_card_lower T hc (n + 1)
  have h3 := Pb_Ebd_le T (t := n + 1) (by omega)
  have h4 := lt_qseq T (n + 1)
  have h5 : Ebd T (Pb T (n + 1)) ≤ (n + 1) * Ebd T (Pb T (n + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h6 : qseq T (n + 1) * 2 ≤ qseq T (n + 1) * D := Nat.mul_le_mul_left _ hD2
  omega

/-! ## 4. The sequence, its sum-of-consecutive-free property, and its upper density -/

/-- the increasing enumeration of `Ainf T` -/
noncomputable def aseq : ℕ → ℕ := Nat.nth (fun x => x ∈ Ainf T)

theorem aseq_strictMono (hinf : (Ainf T).Infinite) : StrictMono (aseq T) := Nat.nth_strictMono hinf

theorem aseq_mem (hinf : (Ainf T).Infinite) (n : ℕ) : aseq T n ∈ Ainf T :=
  Nat.nth_mem_of_infinite hinf n

theorem aseq_pos (hinf : (Ainf T).Infinite) (n : ℕ) : 1 ≤ aseq T n := Ainf_pos T (aseq_mem T hinf n)

theorem range_aseq (hinf : (Ainf T).Infinite) : Set.range (aseq T) = Ainf T :=
  Nat.range_nth_of_infinite hinf

theorem mem_Ag_aseq (hinf : (Ainf T).Infinite) {t i : ℕ} (hi : aseq T i < Nn T t) :
    aseq T i ∈ Ag T (Lset T t) (Wd T t) :=
  (mem_Ag_iff T).mpr ⟨hi, aseq_mem T hinf i⟩

theorem aseq_scf (hinf : (Ainf T).Infinite) : SumOfConsecutiveFree (aseq T) := by
  intro i j k hjk hki hEq
  have hmono := aseq_strictMono T hinf
  rcases Nat.eq_or_lt_of_le hjk with hjk' | hjk'
  · subst hjk'
    rw [Finset.Icc_self, Finset.sum_singleton] at hEq
    have := hmono.injective hEq
    omega
  · have hlt : aseq T i < Nn T (aseq T i) := lt_Nn T _
    have hcsf := (Ag_sub_csf T (Lset_sum_lt T (aseq T i))).2
    have hwin : Finset.Icc (aseq T j) (aseq T k) ∩ Ag T (Lset T (aseq T i)) (Wd T (aseq T i)) =
        (Finset.Icc j k).image (aseq T) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 : y ∈ Ainf T := ((mem_Ag_iff T).mp h3).2
        rw [← range_aseq T hinf] at h4
        obtain ⟨l, rfl⟩ := h4
        exact ⟨l, ⟨hmono.le_iff_le.mp h1, hmono.le_iff_le.mp h2⟩, rfl⟩
      · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
        have h3 : aseq T l < aseq T i := hmono (by omega)
        exact ⟨⟨hmono.monotone h1, hmono.monotone h2⟩, mem_Ag_aseq T hinf (by omega)⟩
    have hcard : 2 ≤
        (Finset.Icc (aseq T j) (aseq T k) ∩ Ag T (Lset T (aseq T i)) (Wd T (aseq T i))).card := by
      rw [hwin, Finset.card_image_of_injective _ hmono.injective, Nat.card_Icc]
      omega
    have hsum : ∑ a ∈ Finset.Icc (aseq T j) (aseq T k) ∩ Ag T (Lset T (aseq T i)) (Wd T (aseq T i)), a =
        aseq T i := by
      rw [hwin, Finset.sum_image (fun x _ y _ h => hmono.injective h)]
      exact hEq.symm
    have hmem : (∑ a ∈ Finset.Icc (aseq T j) (aseq T k) ∩ Ag T (Lset T (aseq T i)) (Wd T (aseq T i)), a) ∈
        Ag T (Lset T (aseq T i)) (Wd T (aseq T i)) := by
      rw [hsum]; exact mem_Ag_aseq T hinf hlt
    exact hcsf _ _ hcard hmem

theorem partialDensity_aseq (hinf : (Ainf T).Infinite) (t : ℕ) :
    partialDensity (Set.range (aseq T)) Set.univ (Nn T t) =
      ((Ag T (Lset T t) (Wd T t)).card : ℝ) / (Nn T t : ℝ) := by
  unfold partialDensity
  have h1 : ((Set.range (aseq T) ∩ Set.univ) ∩ Set.Iio (Nn T t) : Set ℕ) =
      ↑(Ag T (Lset T t) (Wd T t)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe, range_aseq T hinf]
    rw [mem_Ag_iff]
    exact and_comm
  have h2 : (Set.univ ∩ Set.Iio (Nn T t) : Set ℕ) = ↑(Finset.range (Nn T t)) := by
    ext x; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem partialDensity_ge {D : ℕ} (hinf : (Ainf T).Infinite) (hc : Count T D) (t : ℕ) (ht : 1 ≤ t) :
    (D : ℝ) / (Mm T : ℝ) - 1 / ((Mm T : ℝ) * t) ≤
      partialDensity (Set.range (aseq T)) Set.univ (Nn T t) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hq0 : (0 : ℝ) < qseq T t := by exact_mod_cast qseq_pos T t
  have hM0 : (0 : ℝ) < Mm T := by exact_mod_cast Mm_pos T
  have hE : (Ebd T (Pb T t) : ℝ) * t ≤ qseq T t := by
    have := Pb_Ebd_le T ht
    rw [mul_comm] at this
    exact_mod_cast this
  have hlow : (qseq T t : ℝ) * D ≤ (Ag T (Lset T t) (Wd T t)).card + Ebd T (Pb T t) := by
    exact_mod_cast Ag_card_lower T hc t
  have hN : (Nn T t : ℝ) = Mm T * qseq T t := by exact_mod_cast Nn_eq T t
  rw [partialDensity_aseq T hinf, hN, le_div_iff₀ (mul_pos hM0 hq0)]
  have e : ((D : ℝ) / (Mm T : ℝ) - 1 / ((Mm T : ℝ) * t)) * ((Mm T : ℝ) * (qseq T t : ℝ)) =
      (qseq T t : ℝ) * D - qseq T t / t := by
    field_simp
  rw [e]
  have : (Ebd T (Pb T t) : ℝ) ≤ qseq T t / t := by rw [le_div_iff₀ ht0]; exact hE
  linarith

/-- **Main theorem (table-generic).**  For a table `T` with certificate numbers `S1 = ∑ |E_c|`,
`S2 = ∑_{k ≥ H} |F_k|`, `P = Q m`, `D + S2 = m S1 + H P` and `2 ≤ D`, there is an infinite strictly increasing
sequence of positive integers, none the sum of consecutive earlier terms (upstream `Erdos839.SumOfConsecutiveFree`),
whose range has upper density at least `D / (2 H P)`. -/
theorem erdos839_gen {S1 S2 D m : ℕ} (hm : T.P = T.Q * m)
    (hS1 : ∑ c ∈ Finset.Ico T.c0 T.H, (T.E c).toFinset.card = S1)
    (hS2 : ∑ k ∈ Finset.Ico T.H (2 * T.H), T.FcntB k = S2)
    (hD : D + S2 = m * S1 + T.H * T.P) (hD2 : 2 ≤ D) :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ SumOfConsecutiveFree a ∧
      ((D : ℝ) / ((2 * T.H * T.P : ℕ) : ℝ)) ≤ upperDensity (Set.range a) := by
  have hc : Count T D := fun L q u hq hL hu => count_D T hm hS1 hS2 hD hq hL hu
  have hinf : (Ainf T).Infinite := Ainf_infinite T hc hD2
  refine ⟨aseq T, aseq_pos T hinf, aseq_strictMono T hinf, aseq_scf T hinf, ?_⟩
  have hMdef : ((2 * T.H * T.P : ℕ) : ℝ) = (Mm T : ℝ) := rfl
  rw [hMdef]
  have hM1 : (1 : ℝ) ≤ Mm T := by exact_mod_cast Mm_pos T
  have hM0 : (0 : ℝ) < Mm T := by linarith
  unfold upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfreq : ∃ᶠ b in Filter.atTop,
      (D : ℝ) / (Mm T : ℝ) - ε ≤ partialDensity (Set.range (aseq T)) Set.univ b := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨T0, hT0⟩ := exists_nat_gt (1 / ε)
    set t := max (max a T0) 1 with ht
    have ht1 : 1 ≤ t := le_max_right _ _
    have hta : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have htT : T0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨Nn T t, le_trans hta (lt_Nn T t).le, ?_⟩
    have h1 := partialDensity_ge T hinf hc t ht1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have htT' : (T0 : ℝ) ≤ t := by exact_mod_cast htT
    have h2 : 1 < (t : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hT0
      nlinarith
    have h3 : 1 / ((Mm T : ℝ) * t) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hM0 ht0)]
      have h4 : (t : ℝ) * ε * 1 ≤ (t : ℝ) * ε * Mm T :=
        mul_le_mul_of_nonneg_left hM1 (mul_pos ht0 hε).le
      nlinarith
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun b : ℕ => partialDensity (Set.range (aseq T)) Set.univ b) :=
    Filter.isBoundedUnder_of ⟨1, fun b => partialDensity_le_one _ b⟩
  have := Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

end Global

end Erdos839Gen
