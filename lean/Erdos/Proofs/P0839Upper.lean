import Mathlib
import Erdos.Proofs.P0839
import Erdos.Proofs.P0867Upper

/-! # Erdos 839 - the matching upper bound `2/3` for the upper density of an infinite sum-of-consecutive-free sequence

`Erdos839Night.erdos839_upper_density_13837_25200` (`Erdos.Proofs.P0839`) and `Erdos839Q72.erdos839_upper_density_6233_11340`
(`Erdos.Proofs.P0839Q72`) are LOWER bounds for the best upper density of an infinite sequence with no term equal to a
sum of consecutive earlier terms.  This module proves the matching UPPER bound `2/3` (Adenwalla's argument of `#867`,
as recorded on the site pages of `#839` and `#867`), by transferring `Erdos867Upper.erdos_867.variants.adenwalla`
(`Erdos.Proofs.P0867Upper`; statement copied from upstream formal-conjectures c83a94d) to the initial segments of the sequence:

* `initSeg a N` = the terms of `a` in `[1, N]`;
* `csf_initSeg`: for a strictly increasing positive `a` with `SumOfConsecutiveFree a`, `initSeg a N` is
  `ConsecutiveSumFree` (an interval `[m, n]` meets `range a` in the terms with index in an interval `[j, k]`; if their sum were a
  term `a i` then `a i > a k` forces `k < i`, contradicting `SumOfConsecutiveFree`);
* `partialDensity_eq`: `partialDensity (range a) univ b = |initSeg a (b-1)| / b` for `b >= 1`;
* `upperDensity_le_two_thirds`: `upperDensity (range a) <= 2/3`.

Together with the lower bound this closes, in Lean, the interval for the supremum `s` of the upper densities of such
sequences: `6233/11340 <= s <= 2/3` (`6233/11340 = 0.549647`).  Nothing here touches the two open questions of `#839`.
`SumOfConsecutiveFree`, `partialDensity`, `upperDensity` are the verbatim upstream definitions copied in `Erdos.Proofs.P0839`. -/

namespace Erdos839Upper
open Finset Filter
open Erdos839Night (SumOfConsecutiveFree upperDensity partialDensity)

open Classical in
/-- the terms of `a` lying in `[1, N]` -/
noncomputable def initSeg (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => x ∈ Set.range a)

theorem mem_initSeg {a : ℕ → ℕ} {N x : ℕ} : x ∈ initSeg a N ↔ (1 ≤ x ∧ x ≤ N) ∧ x ∈ Set.range a := by
  unfold initSeg
  simp only [Finset.mem_filter, Finset.mem_Icc]

theorem initSeg_subset (a : ℕ → ℕ) (N : ℕ) : initSeg a N ⊆ Finset.Icc 1 N := by
  intro x hx
  rw [Finset.mem_Icc]
  exact (mem_initSeg.mp hx).1

/-- the initial segments of a sum-of-consecutive-free sequence are consecutive-sum-free (upstream `#867` notion) -/
theorem csf_initSeg {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hscf : SumOfConsecutiveFree a) (N : ℕ) : Erdos867Upper.ConsecutiveSumFree (initSeg a N) := by
  intro m n hcard hmem
  set U := Finset.Icc m n ∩ initSeg a N with hU
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hmin : U.min' hne ∈ U := Finset.min'_mem U hne
  have hmax : U.max' hne ∈ U := Finset.max'_mem U hne
  have hrange : ∀ x ∈ U, ∃ l, a l = x := by
    intro x hx
    have h := (mem_initSeg.mp (Finset.mem_inter.mp hx).2).2
    exact h
  obtain ⟨j, hj⟩ := hrange _ hmin
  obtain ⟨k, hk⟩ := hrange _ hmax
  have hjk' : U.min' hne < U.max' hne := Finset.min'_lt_max'_of_card U (by omega)
  have hjk : j < k := by
    rw [← hj, ← hk] at hjk'
    exact hmono.lt_iff_lt.mp hjk'
  have hUeq : U = (Finset.Icc j k).image a := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := hrange x hx
      have h1 : U.min' hne ≤ x := Finset.min'_le U x hx
      have h2 : x ≤ U.max' hne := Finset.le_max' U x hx
      rw [← hj, ← hl] at h1
      rw [← hk, ← hl] at h2
      exact Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨hmono.le_iff_le.mp h1, hmono.le_iff_le.mp h2⟩, hl⟩
    · intro hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hjl, hlk⟩ := Finset.mem_Icc.mp hl
      have hjU := Finset.mem_inter.mp (hj ▸ hmin)
      have hkU := Finset.mem_inter.mp (hk ▸ hmax)
      have hm := (Finset.mem_Icc.mp hjU.1).1
      have hn := (Finset.mem_Icc.mp hkU.1).2
      have hkN := (mem_initSeg.mp hkU.2).1.2
      have h1 : a j ≤ a l := hmono.monotone hjl
      have h2 : a l ≤ a k := hmono.monotone hlk
      refine Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_initSeg.mpr ⟨⟨hpos l, by omega⟩, ⟨l, rfl⟩⟩⟩
  have hsum : ∑ x ∈ U, x = ∑ l ∈ Finset.Icc j k, a l := by
    rw [hUeq, Finset.sum_image (fun x _ y _ h => hmono.injective h)]
  rw [hsum] at hmem
  obtain ⟨_, i, hi⟩ := mem_initSeg.mp hmem
  have hpair : a j + a k ≤ ∑ l ∈ Finset.Icc j k, a l := by
    rw [← Finset.sum_pair (f := a) (Nat.ne_of_lt hjk)]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hjk.le⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_Icc.mpr ⟨hjk.le, le_rfl⟩
  have hak : a k < a i := by
    have := hpos j
    omega
  exact hscf i j k hjk.le (hmono.lt_iff_lt.mp hak) hi

theorem partialDensity_eq {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (b : ℕ) (hb : 1 ≤ b) :
    partialDensity (Set.range a) Set.univ b = ((initSeg a (b - 1)).card : ℝ) / (b : ℝ) := by
  unfold partialDensity
  have h1 : ((Set.range a ∩ Set.univ) ∩ Set.Iio b : Set ℕ) = ↑(initSeg a (b - 1)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe, mem_initSeg]
    constructor
    · rintro ⟨hx, hxb⟩
      obtain ⟨n, rfl⟩ := hx
      exact ⟨⟨hpos n, by omega⟩, ⟨n, rfl⟩⟩
    · rintro ⟨⟨_, hxb⟩, hx⟩
      exact ⟨hx, by omega⟩
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext x; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

/-- **The matching upper bound.**  Every strictly increasing, positive, sum-of-consecutive-free sequence has upper density
at most `2/3` (Adenwalla's argument, via `Erdos867Upper.erdos_867.variants.adenwalla`). -/
theorem upperDensity_le_two_thirds {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hscf : SumOfConsecutiveFree a) : upperDensity (Set.range a) ≤ 2 / 3 := by
  unfold upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Erdos867Upper.erdos_867.variants.adenwalla ε hε)
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun b : ℕ => partialDensity (Set.range a) Set.univ b) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) (fun b => by
      unfold partialDensity
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hlim : Filter.atTop.limsup (fun b : ℕ => partialDensity (Set.range a) Set.univ b) ≤ 2 / 3 + ε := by
    apply Filter.limsup_le_of_le hcb
    filter_upwards [Filter.eventually_ge_atTop (M + 1)] with b hb
    have hb1 : 1 ≤ b := by omega
    rw [partialDensity_eq hpos b hb1]
    have hA := hM (b - 1) (by omega) (initSeg a (b - 1)) (initSeg_subset a (b - 1))
      (csf_initSeg hpos hmono hscf (b - 1))
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    rw [div_le_iff₀ hb0]
    have hsub : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
    have hc : (0 : ℝ) ≤ 2 / 3 + ε := by positivity
    calc ((initSeg a (b - 1)).card : ℝ) ≤ (2 / 3 + ε) * ((b - 1 : ℕ) : ℝ) := hA
      _ ≤ (2 / 3 + ε) * (b : ℝ) := mul_le_mul_of_nonneg_left hsub hc
  linarith

end Erdos839Upper
