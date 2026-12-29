import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Erdos.Proofs.IntervalDefs

/-!
# Explicit Infinite Erdős #839 Sequence with `upperDensity = 1/2`, `lowerDensity = 0`,
# `logDensity = 0`, and Divergent Reciprocal Sum `∑_{a ≤ x} 1/a ≥ (1.19 - o(1)) ln ln x → ∞`

Clean-room 2-layer `mod 3` buffered-splicing construction (`18 | M_k`) discovered in
Campaign V Round 7–8 (Subagent D, Objective 4).

Key definitions:
- `B_1 = {1}`, `S_1 = 1`.
- For `k ≥ 2`, let `S = ∑_{a ∈ P_{k-1}} a`, `M_k` = smallest multiple of `18` ≥ `max(k * S, 12 * (S + 10))`.
  - `y1 = M_k / 3 + 1` (≡ 1 mod 3)
  - `y2 = min{t > y1 + S : t ≡ 2 mod 3}`
  - `zL = max{t ≤ y1 + y2 : t ≡ 1 mod 3}`
  - `zR = min{t > y1 + y2 + S : t ≡ 2 mod 3}`
  - `midLo = M_k / 2 + 3`, `midHi = 2 * M_k / 3` (both ≡ 0 mod 3)
  - `B_k = {y1} ∪ {x ∈ [y2, M_k] : x % 3 ≠ 0 ∧ ¬(zL < x ∧ x < zR)} ∪ {x ∈ [midLo, midHi] : x % 3 = 0}`

ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

open Filter Set Finset Real

namespace Erdos839DivRecip

/-- Smallest multiple of `18` that is `≥ n`. -/
def ceil18 (n : Nat) : Nat := ((n + 17) / 18) * 18

lemma ceil18_ge (n : Nat) : n ≤ ceil18 n := by unfold ceil18; omega
lemma ceil18_le (n : Nat) : ceil18 n ≤ n + 17 := by unfold ceil18; omega
lemma ceil18_dvd (n : Nat) : 18 ∣ ceil18 n := ⟨(n + 17) / 18, by unfold ceil18; ring⟩

structure BlockParams where
  M     : Nat
  y1    : Nat
  y2    : Nat
  zL    : Nat
  zR    : Nat
  midLo : Nat
  midHi : Nat
  deriving Repr

/-- Exact `2`-layer `mod 3` block parameters given step `k` and prefix sum `S`. -/
def mkParams (k S : Nat) : BlockParams :=
  let M := ceil18 (max (k * S) (12 * (S + 10)))
  let y1 := M / 3 + 1
  -- smallest t > y1 + S with t % 3 = 2
  let y2 := y1 + S + 1 + ((2 + 3 - (y1 + S + 1) % 3) % 3)
  -- largest t ≤ y1 + y2 with t % 3 = 1
  let zL := y1 + y2 - (((y1 + y2) + 3 - 1) % 3)
  -- smallest t > y1 + y2 + S with t % 3 = 2
  let zR := y1 + y2 + S + 1 + ((2 + 3 - (y1 + y2 + S + 1) % 3) % 3)
  let midLo := M / 2 + 3
  let midHi := 2 * M / 3
  ⟨M, y1, y2, zL, zR, midLo, midHi⟩

/-- Block `B_k` as a finite set of positive integers. -/
def blockSet (p : BlockParams) : Finset Nat :=
  ({p.y1} : Finset Nat) ∪
  ((Finset.Icc p.y2 p.M).filter (fun x => x % 3 ≠ 0 ∧ ¬(p.zL < x ∧ x < p.zR))) ∪
  ((Finset.Icc p.midLo p.midHi).filter (fun x => x % 3 = 0))

/-- Recursive construction of `(prefix Finset, prefix sum, latest BlockParams)` at stage `k ≥ 1`. -/
def stageState : Nat → Finset Nat × Nat
  | 0 => (∅, 0)
  | 1 => ({1}, 1)
  | k + 1 =>
    let (P, S) := stageState k
    let bp := mkParams (k + 1) S
    let B := blockSet bp
    (P ∪ B, S + ∑ x ∈ B, x)

def prefixSet (k : Nat) : Finset Nat := (stageState k).1
def prefixSum (k : Nat) : Nat := (stageState k).2
def paramsAt (k : Nat) : BlockParams := mkParams k (prefixSum (k - 1))
def blockAt (k : Nat) : Finset Nat := if k ≤ 1 then ({1} : Finset Nat) else blockSet (paramsAt k)

lemma mkParams_props {k S : Nat} (_hk : 2 ≤ k) (hS : 1 ≤ S) :
    let p := mkParams k S
    18 ∣ p.M ∧
    k * S ≤ p.M ∧
    12 * (S + 10) ≤ p.M ∧
    p.y1 % 3 = 1 ∧
    p.y2 % 3 = 2 ∧
    p.zL % 3 = 1 ∧
    p.zR % 3 = 2 ∧
    p.midLo % 3 = 0 ∧
    p.midHi % 3 = 0 ∧
    S < p.y1 ∧
    p.y1 + S < p.y2 ∧
    p.y2 ≤ p.y1 + S + 3 ∧
    p.y2 < p.midLo ∧
    p.y1 + p.y2 - 2 ≤ p.zL ∧
    p.zL ≤ p.y1 + p.y2 ∧
    p.midHi < p.zL ∧
    p.y1 + p.y2 + S < p.zR ∧
    p.zR ≤ p.y1 + p.y2 + S + 3 ∧
    p.zR ≤ p.M ∧
    p.midLo < p.midHi ∧
    3 * p.y1 = p.M + 3 := by
  dsimp only [mkParams]
  set M := ceil18 (max (k * S) (12 * (S + 10)))
  have h18 : 18 ∣ M := ceil18_dvd _
  obtain ⟨q, hq⟩ := h18
  have hge_k : k * S ≤ M := le_trans (le_max_left _ _) (ceil18_ge _)
  have hge_12 : 12 * (S + 10) ≤ M := le_trans (le_max_right _ _) (ceil18_ge _)
  have hq_ge : 1 ≤ q := by omega
  refine ⟨⟨q, hq⟩, hge_k, hge_12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma mem_blockSet_bounds {p : BlockParams} (h1 : p.y1 ≤ p.y2) (h2 : p.y2 < p.midLo)
    (h3 : p.midLo < p.midHi) (h4 : p.midHi < p.zL) (h5 : p.zL < p.zR) (h6 : p.zR ≤ p.M)
    {x : Nat} (hx : x ∈ blockSet p) : p.y1 ≤ x ∧ x ≤ p.M := by
  simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at hx
  rcases hx with (rfl | ⟨⟨ha, hb⟩, _⟩) | ⟨⟨ha, hb⟩, _⟩ <;> omega

lemma blockSet_no_gap1 {p : BlockParams} (_h1 : p.y1 < p.y2) (h2 : p.y2 < p.midLo)
    {x : Nat} (hlo : p.y1 < x) (hhi : x < p.y2) : x ∉ blockSet p := by
  simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
  rintro ((rfl | ⟨⟨ha, _⟩, _⟩) | ⟨⟨ha, _⟩, _⟩) <;> omega

lemma blockSet_no_gap2 {p : BlockParams} (h1 : p.y1 < p.y2) (h2 : p.y2 < p.midLo) (h3 : p.midLo < p.midHi)
    (h4 : p.midHi < p.zL) (_h5 : p.zL < p.zR)
    {x : Nat} (hlo : p.zL < x) (hhi : x < p.zR) : x ∉ blockSet p := by
  simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
  rintro ((rfl | ⟨_, _, hng⟩) | ⟨⟨_, hb⟩, _⟩)
  · omega
  · exact hng ⟨hlo, hhi⟩
  · omega

/-- Every consecutive pair `a < b` inside `blockSet p` has `a + b ∉ blockSet p`. -/
lemma blockSet_pair_not_mem {p : BlockParams}
    (hM18 : 18 ∣ p.M) (hy1_def : p.y1 = p.M / 3 + 1)
    (hmidLo_def : p.midLo = p.M / 2 + 3) (hmidHi_def : p.midHi = 2 * p.M / 3)
    (hy1m : p.y1 % 3 = 1) (hy2m : p.y2 % 3 = 2) (hzLm : p.zL % 3 = 1) (hzRm : p.zR % 3 = 2)
    (h1 : p.y1 < p.y2) (h2 : p.y2 < p.midLo) (h3 : p.midLo < p.midHi)
    (h4 : p.midHi < p.zL) (h5 : p.zL < p.zR) (h6 : p.zR ≤ p.M)
    {a b : Nat} (ha : a ∈ blockSet p) (hb : b ∈ blockSet p) (hab : a < b)
    (hconsec : ∀ x, a < x → x < b → x ∉ blockSet p) : a + b ∉ blockSet p := by
  have ha_bd := mem_blockSet_bounds (le_of_lt h1) h2 h3 h4 h5 h6 ha
  have hb_bd := mem_blockSet_bounds (le_of_lt h1) h2 h3 h4 h5 h6 hb
  obtain ⟨q, hq⟩ := hM18
  -- If `a ≥ midLo - 1`, then `b ≥ midLo`, so `a + b ≥ 2*midLo - 1 = M + 5 > M`.
  by_cases hhi_a : p.midLo - 1 ≤ a
  · intro hmem
    have hbd := mem_blockSet_bounds (le_of_lt h1) h2 h3 h4 h5 h6 hmem
    omega
  -- Otherwise `a < midLo - 1`, so `a` is `y1` or `∈ [y2, midLo - 2]` with `a % 3 ≠ 0`.
  -- Claim: `b ≤ midLo - 1` and `a % 3 + b % 3 = 3`, hence `(a + b) % 3 = 0` and `a + b > midHi`!
  have hsum_gt : p.midHi < a + b := by
    by_cases ha1 : a = p.y1
    · have : p.y2 ≤ b := by
        by_contra hlt; exact blockSet_no_gap1 h1 h2 (by omega) (by omega) hb
      omega
    · have : p.y2 ≤ a := by
        simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with (rfl | ⟨⟨hlo, _⟩, _⟩) | ⟨⟨hlo, _⟩, _⟩ <;> omega
      omega
  have hsum_mod : (a + b) % 3 = 0 := by
    have ham : a % 3 ≠ 0 := by
      simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha with (rfl | ⟨_, hm, _⟩) | ⟨⟨hlo, _⟩, _⟩ <;> omega
    by_cases ha1 : a = p.y1
    · by_cases hb2 : b = p.y2
      · omega
      · exfalso
        have hmem_y2 : p.y2 ∈ blockSet p := by
          simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl (Or.inr ⟨⟨le_rfl, by omega⟩, by omega, fun h => by omega⟩)
        have hlt_y2 : p.y2 < b := by
          by_contra hle; exact blockSet_no_gap1 h1 h2 (by omega) (by omega) hb
        exact hconsec p.y2 (by omega) hlt_y2 hmem_y2
    · -- `a ∈ [y2, midLo - 2]` with `a % 3 ∈ {1, 2}`
      have ha_lo : p.y2 ≤ a := by
        simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with (rfl | ⟨⟨hlo, _⟩, _⟩) | ⟨⟨hlo, _⟩, _⟩ <;> omega
      by_cases hm1 : a % 3 = 1
      · have hnxt_mem : a + 1 ∈ blockSet p := by
          simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
        have hb_eq : b = a + 1 := by
          by_contra hne; exact hconsec (a + 1) (by omega) (by omega) hnxt_mem
        omega
      · have hm2 : a % 3 = 2 := by omega
        have hnxt_mem : a + 2 ∈ blockSet p := by
          simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
        have hno1 : a + 1 ∉ blockSet p := by
          simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
          rintro ((heq | ⟨_, hm, _⟩) | ⟨⟨hlo, _⟩, _⟩) <;> omega
        have hb_eq : b = a + 2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : b = a + 1 := by omega
            subst this; exact hno1 hb
          · exact hconsec (a + 2) (by omega) hgt hnxt_mem
        omega
  intro hmem
  simp only [blockSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with (h1' | ⟨_, hm, _⟩) | ⟨⟨_, hhi⟩, _⟩ <;> omega

lemma stageState_props (k : Nat) :
    (∀ x ∈ (stageState k).1, 1 ≤ x) ∧
    (stageState k).2 = ∑ x ∈ (stageState k).1, x ∧
    (1 ≤ k → 1 ≤ (stageState k).2) ∧
    (∀ m n : Nat, 2 ≤ (Finset.Icc m n ∩ (stageState k).1).card →
      (∑ x ∈ Finset.Icc m n ∩ (stageState k).1, x) ∉ (stageState k).1) := by
  induction k with
  | zero =>
    simp [stageState]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨by simp [stageState], by simp [stageState], by simp [stageState], ?_⟩
      intro m n hcard
      change 2 ≤ (Finset.Icc m n ∩ ({1} : Finset Nat)).card at hcard
      have : (Finset.Icc m n ∩ ({1} : Finset Nat)).card ≤ 1 := by
        calc _ ≤ ({1} : Finset Nat).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := by simp
      omega
    | succ k' =>
      set P := (stageState (k' + 1)).1
      set S := (stageState (k' + 1)).2
      let p := mkParams (k' + 2) S
      let B := blockSet p
      obtain ⟨hP_pos, hS_eq, hS_pos_fn, hP_csf⟩ := ih
      have hS_pos : 1 ≤ S := hS_pos_fn (by omega)
      have hpr := mkParams_props (k := k' + 2) (S := S) (by omega) hS_pos
      change 18 ∣ p.M ∧ (k' + 2) * S ≤ p.M ∧ 12 * (S + 10) ≤ p.M ∧
        p.y1 % 3 = 1 ∧ p.y2 % 3 = 2 ∧ p.zL % 3 = 1 ∧ p.zR % 3 = 2 ∧
        p.midLo % 3 = 0 ∧ p.midHi % 3 = 0 ∧ S < p.y1 ∧ p.y1 + S < p.y2 ∧
        p.y2 ≤ p.y1 + S + 3 ∧ p.y2 < p.midLo ∧ p.y1 + p.y2 - 2 ≤ p.zL ∧
        p.zL ≤ p.y1 + p.y2 ∧ p.midHi < p.zL ∧ p.y1 + p.y2 + S < p.zR ∧
        p.zR ≤ p.y1 + p.y2 + S + 3 ∧ p.zR ≤ p.M ∧ p.midLo < p.midHi ∧
        3 * p.y1 = p.M + 3 at hpr
      rcases hpr with ⟨h18, _, _, hy1m, hy2m, hzLm, hzRm, _, _, hS_lt_y1, hy1S_lt_y2, _,
                       hy2_lt_mid, hzl_lo, hzl_hi, hmid_lt_zl, hzr_lo, _, hzr_le_M, hmid_lt, h3y1⟩
      have h1 : p.y1 < p.y2 := by omega
      have hP_le_S : ∀ x ∈ P, x ≤ S := fun x hx => by
        rw [hS_eq]; exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx
      have hdisj : Disjoint P B := by
        rw [Finset.disjoint_left]; intro x hxP hxB
        have := hP_le_S x hxP
        have := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M hxB).1
        omega
      have hsum_new : S + ∑ x ∈ B, x = ∑ x ∈ P ∪ B, x := by
        rw [Finset.sum_union hdisj, hS_eq]
      have hpos_new : ∀ x ∈ P ∪ B, 1 ≤ x := fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact hP_pos x h
        · have := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M h).1; omega
      have hy1_mem : p.y1 ∈ B := by simp [B, blockSet]
      have hy2_mem : p.y2 ∈ B := by
        simp only [B, blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        exact Or.inl (Or.inr ⟨⟨le_rfl, by omega⟩, by omega, fun h => by omega⟩)
      refine ⟨hpos_new, hsum_new, fun _ => by have h1y : p.y1 ≤ ∑ x ∈ B, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hy1_mem; change 1 ≤ S + ∑ x ∈ B, x; omega, ?_⟩
      intro m n hcard hmem_sum
      set I := Finset.Icc m n ∩ (P ∪ B)
      set IP := I ∩ P
      set IB := I ∩ B
      change 2 ≤ I.card at hcard
      change ∑ x ∈ I, x ∈ P ∪ B at hmem_sum
      have hI_eq : I = IP ∪ IB := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hP | hB
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hP⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hB⟩)
        · intro hx
          rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).1
      have hdj_I : Disjoint IP IB := hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum_split : ∑ x ∈ I, x = (∑ x ∈ IP, x) + (∑ x ∈ IB, x) := by
        rw [hI_eq, Finset.sum_union hdj_I]
      have hsum_IP_le : ∑ x ∈ IP, x ≤ S := by
        rw [hS_eq]; exact Finset.sum_le_sum_of_subset (Finset.inter_subset_right)
      by_cases hIB_empty : IB = ∅
      · -- Run strictly inside `P`
        rw [hIB_empty, Finset.union_empty] at hI_eq
        have hI_IP : I = Finset.Icc m n ∩ P := by
          ext x; constructor
          · intro hx
            have hxP := (Finset.mem_inter.mp (hI_eq ▸ hx)).2
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxP⟩
          · intro hx
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩
        rw [hI_IP] at hcard hmem_sum
        have hleS : ∑ x ∈ Finset.Icc m n ∩ P, x ≤ S := by rw [hS_eq]; exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
        rcases Finset.mem_union.mp hmem_sum with hP | hB
        · exact hP_csf m n hcard hP
        · have := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M hB).1; omega
      · -- `IB` is nonempty
        have hIB_ne : IB.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIB_empty
        have hsum_IB_ge : p.y1 ≤ ∑ x ∈ IB, x := by
          obtain ⟨b, hb⟩ := hIB_ne
          have h1' := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M (Finset.mem_inter.mp hb).2).1
          have h2' := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb
          dsimp only [id] at h2'; omega
        have hsum_not_P : ∑ x ∈ I, x ∉ P := fun hP => by have := hP_le_S _ hP; omega
        have hsum_in_B : ∑ x ∈ I, x ∈ B := (Finset.mem_union.mp hmem_sum).resolve_left hsum_not_P
        have hsum_le_M : ∑ x ∈ I, x ≤ p.M :=
          (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M hsum_in_B).2
        -- Therefore `IB.card ≤ 2`!
        have hIB_card_le2 : IB.card ≤ 2 := by
          by_contra hgt3
          have hge3 : 3 ≤ IB.card := by omega
          have hsum_ge3 : 3 * p.y1 ≤ ∑ x ∈ IB, x := by
            calc 3 * p.y1 ≤ IB.card * p.y1 := Nat.mul_le_mul_right _ hge3
              _ = ∑ _x ∈ IB, p.y1 := by simp
              _ ≤ ∑ x ∈ IB, x := Finset.sum_le_sum fun x hx =>
                (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M (Finset.mem_inter.mp hx).2).1
          omega
        by_cases hIP_empty : IP = ∅
        · -- Run strictly inside `B` of length `2`
          rw [hIP_empty, Finset.empty_union] at hI_eq
          have hcard2 : IB.card = 2 := by rw [hI_eq] at hcard; omega
          obtain ⟨a, b, hab, hIB_pair⟩ := Finset.card_eq_two.mp hcard2
          have hsort : a < b ∨ b < a := lt_or_gt_of_ne hab
          have hpair_bad : ∀ u v : Nat, u < v → IB = {u, v} → False := fun u v huv heq => by
            have hu_mem : u ∈ IB := by rw [heq]; simp
            have hv_mem : v ∈ IB := by rw [heq]; simp
            have huB := (Finset.mem_inter.mp hu_mem).2
            have hvB := (Finset.mem_inter.mp hv_mem).2
            have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu_mem).1).1
            have hvI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv_mem).1).1
            have hconsec : ∀ x, u < x → x < v → x ∉ B := fun x hux hxv hxB => by
              have hxIB : x ∈ IB := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hxB⟩, hxB⟩
              rw [heq] at hxIB; simp at hxIB; omega
            have hsum_uv : ∑ x ∈ I, x = u + v := by rw [hI_eq, heq, Finset.sum_pair (ne_of_lt huv)]
            rw [hsum_uv] at hsum_in_B
            exact blockSet_pair_not_mem h18 rfl rfl rfl hy1m hy2m hzLm hzRm h1 hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M huB hvB huv hconsec hsum_in_B
          rcases hsort with hlt | hgt
          · exact hpair_bad a b hlt hIB_pair
          · exact hpair_bad b a hgt (by rw [hIB_pair, Finset.pair_comm])
        · -- Crossing run: `IP` nonempty and `IB` nonempty (size 1 or 2)
          have hIP_ne : IP.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIP_empty
          have hsum_IP_pos : 1 ≤ ∑ x ∈ IP, x := by
            obtain ⟨a, ha⟩ := hIP_ne
            have := hP_pos a (Finset.mem_inter.mp ha).2
            have := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
            dsimp only [id] at this; omega
          have hy1_in_IB : p.y1 ∈ IB := by
            obtain ⟨a, ha⟩ := hIP_ne
            have ha_le := hP_le_S a (Finset.mem_inter.mp ha).2
            have ha_lo := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1).1
            obtain ⟨b, hb⟩ := hIB_ne
            have hb_hi := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1).2
            have hb_ge := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M (Finset.mem_inter.mp hb).2).1
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hy1_mem⟩, hy1_mem⟩
          by_cases h1B : IB.card = 1
          · have hIB_eq : IB = {p.y1} := by
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1B
              rw [hx] at hy1_in_IB; simp at hy1_in_IB; rw [hx, hy1_in_IB]
            rw [hIB_eq, Finset.sum_singleton] at hsum_split
            rw [hsum_split] at hsum_in_B
            exact blockSet_no_gap1 h1 hy2_lt_mid (by omega) (by omega) hsum_in_B
          · have h2B : IB.card = 2 := by have := Finset.card_pos.mpr hIB_ne; omega
            have hy2_in_IB : p.y2 ∈ IB := by
              obtain ⟨a, ha⟩ := hIP_ne
              have ha_le := hP_le_S a (Finset.mem_inter.mp ha).2
              have ha_lo := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1).1
              have hne_y1 : (IB.erase p.y1).Nonempty := by
                have := Finset.card_erase_of_mem hy1_in_IB
                exact Finset.card_pos.mp (by omega)
              obtain ⟨b, hb⟩ := hne_y1
              have hb_ne := (Finset.mem_erase.mp hb).1
              have hb_mem := (Finset.mem_erase.mp hb).2
              have hb_ge_y2 : p.y2 ≤ b := by
                by_contra hlt
                have hgt := (mem_blockSet_bounds (le_of_lt h1) hy2_lt_mid hmid_lt hmid_lt_zl (by omega) hzr_le_M (Finset.mem_inter.mp hb_mem).2).1
                exact blockSet_no_gap1 h1 hy2_lt_mid (by omega) (by omega) (Finset.mem_inter.mp hb_mem).2
              have hb_hi := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb_mem).1).1).2
              exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hy2_mem⟩, hy2_mem⟩
            have hIB_eq : IB = {p.y1, p.y2} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h2B, Finset.card_pair (ne_of_lt h1)])).symm
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            rw [hIB_eq, Finset.sum_pair (ne_of_lt h1)] at hsum_split
            rw [hsum_split] at hsum_in_B
            exact blockSet_no_gap2 h1 hy2_lt_mid hmid_lt hmid_lt_zl (by omega) (by omega) (by omega) hsum_in_B

/-! ## Part 2: Infinite Sequence `a : ℕ → ℕ`, Densities, & `1.19 ln ln x` Reciprocal Divergence -/

/-- Exact telescoping lower bound for a mod-`3` arithmetic progression:
    zero error term! -/
lemma ap_recip_sum_ge (a b r : Nat) (ha : 1 ≤ a) (hr : r < 3) (hlo : a + 3 ≤ b) :
    (1 / 3 : ℝ) * (Real.log (b : ℝ) - Real.log ((a + 3 : Nat) : ℝ)) ≤
      ∑ x ∈ (Finset.Icc a b).filter (fun x => x % 3 = r), (1 : ℝ) / (x : ℝ) := by
  have hstep : ∀ m : Nat, 1 ≤ m →
      (1 / 3 : ℝ) * (Real.log ((m + 3 : Nat) : ℝ) - Real.log (m : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm3 : (0 : ℝ) < ((m + 3 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m + 3)
    have hlog : Real.log (((m + 3 : Nat) : ℝ) / (m : ℝ)) ≤ ((m + 3 : Nat) : ℝ) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm3 hmR)
    rw [Real.log_div (ne_of_gt hm3) (ne_of_gt hmR)] at hlog
    have hrhs : ((m + 3 : Nat) : ℝ) / (m : ℝ) - 1 = 3 / (m : ℝ) := by
      push_cast; field_simp [ne_of_gt hmR]; ring
    rw [hrhs] at hlog
    have hmul : (1 / 3 : ℝ) * (3 / (m : ℝ)) = 1 / (m : ℝ) := by ring
    linarith [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  let first := a + (r + 3 - a % 3) % 3
  have hf_ge : a ≤ first := by omega
  have hf_le : first ≤ a + 2 := by omega
  have hf_mod : first % 3 = r := by omega
  have hf_pos : 1 ≤ first := by omega
  have hf_le_b : first ≤ b := by omega
  let m := (b - first) / 3
  have hinj : Function.Injective (fun i : Nat => first + 3 * i) := fun i j h => by dsimp at h; omega
  have hsub : (Finset.range (m + 1)).image (fun i => first + 3 * i) ⊆
      (Finset.Icc a b).filter (fun x => x % 3 = r) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi_le : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have h3m : 3 * m ≤ b - first := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have htele : ∀ n : Nat,
      (1 / 3 : ℝ) * (Real.log ((first + 3 * n : Nat) : ℝ) - Real.log (first : ℝ)) ≤
        ∑ i ∈ Finset.range n, (1 : ℝ) / ((first + 3 * i : Nat) : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (first + 3 * n) (by omega)
      have heq : first + 3 * n + 3 = first + 3 * (n + 1) := by omega
      rw [heq] at hs
      linarith
  have hlast_gt : b ≤ first + 3 * (m + 1) := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog_hi : Real.log (b : ℝ) ≤ Real.log ((first + 3 * (m + 1) : Nat) : ℝ) :=
    Real.log_le_log hb_pos (by exact_mod_cast hlast_gt)
  have hf_posR : (0 : ℝ) < (first : ℝ) := by exact_mod_cast hf_pos
  have hlog_lo : Real.log (first : ℝ) ≤ Real.log ((a + 3 : Nat) : ℝ) :=
    Real.log_le_log hf_posR (by exact_mod_cast (by omega : first ≤ a + 3))
  have hsum_img : ∑ x ∈ (Finset.range (m + 1)).image (fun i => first + 3 * i), (1 : ℝ) / (x : ℝ) =
      ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((first + 3 * i : Nat) : ℝ) :=
    Finset.sum_image (fun i _ j _ h => hinj h)
  have hsum_sub : ∑ x ∈ (Finset.range (m + 1)).image (fun i => first + 3 * i), (1 : ℝ) / (x : ℝ) ≤
      ∑ x ∈ (Finset.Icc a b).filter (fun x => x % 3 = r), (1 : ℝ) / (x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith [htele (m + 1)]

lemma prefixSet_mono {j k : Nat} (h : j ≤ k) : prefixSet j ⊆ prefixSet k := by
  induction k, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m _ ih =>
    intro x hx
    have hx' := ih hx
    cases m with
    | zero => simp [prefixSet, stageState] at hx'
    | succ m' =>
      change x ∈ (stageState (m' + 1)).1 at hx'
      change x ∈ (stageState (m' + 1)).1 ∪ blockSet (mkParams (m' + 2) (stageState (m' + 1)).2)
      exact Finset.mem_union_left _ hx'

lemma prefixSum_eq (k : Nat) : prefixSum k = ∑ x ∈ prefixSet k, x := (stageState_props k).2.1
lemma prefixSum_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ prefixSum k := (stageState_props k).2.2.1 hk
lemma prefixSet_succ (k : Nat) (hk : 1 ≤ k) :
    prefixSet (k + 1) = prefixSet k ∪ blockSet (paramsAt (k + 1)) := by
  cases k with
  | zero => omega
  | succ k' => rfl

lemma prefixSum_le_params_M (k : Nat) (hk : 2 ≤ k) :
    prefixSum (k - 1) < (paramsAt k).y1 ∧ (paramsAt k).M ≤ prefixSum k ∧
    k * prefixSum (k - 1) ≤ (paramsAt k).M ∧ 12 * (prefixSum (k - 1) + 10) ≤ (paramsAt k).M := by
  cases k with
  | zero => omega
  | succ k' =>
    have hS : 1 ≤ prefixSum k' := prefixSum_pos (by omega)
    have hpr := mkParams_props (k := k' + 1) (S := prefixSum k') hk hS
    change 18 ∣ (paramsAt (k' + 1)).M ∧ (k' + 1) * prefixSum k' ≤ (paramsAt (k' + 1)).M ∧
      12 * (prefixSum k' + 10) ≤ (paramsAt (k' + 1)).M ∧ _ at hpr
    rcases hpr with ⟨h18, hkm, h12, _, _, _, _, _, _, hS_y1, _, hy2_hi, hy2_mid, hzl_lo, hzl_hi, hmid_zl, hzr_lo, hzr_hi, hzr_M, hmid_lt, _⟩
    have hM3 : (paramsAt (k' + 1)).M % 3 = 0 := by obtain ⟨q, hq⟩ := h18; omega
    have hy2_le_M2 : (paramsAt (k' + 1)).y2 ≤ (paramsAt (k' + 1)).M - 2 := by
      have : (mkParams (k' + 1) (prefixSum k')).y1 = (mkParams (k' + 1) (prefixSum k')).M / 3 + 1 := rfl
      change (mkParams (k' + 1) (prefixSum k')).y2 ≤ (mkParams (k' + 1) (prefixSum k')).M - 2
      change (mkParams (k' + 1) (prefixSum k')).y2 ≤ (mkParams (k' + 1) (prefixSum k')).y1 + prefixSum k' + 3 at hy2_hi
      change 12 * (prefixSum k' + 10) ≤ (mkParams (k' + 1) (prefixSum k')).M at h12
      omega
    have hzR_le_M2 : (paramsAt (k' + 1)).zR ≤ (paramsAt (k' + 1)).M - 2 := by
      have : (mkParams (k' + 1) (prefixSum k')).y1 = (mkParams (k' + 1) (prefixSum k')).M / 3 + 1 := rfl
      change (mkParams (k' + 1) (prefixSum k')).zR ≤ (mkParams (k' + 1) (prefixSum k')).M - 2
      change (mkParams (k' + 1) (prefixSum k')).y2 ≤ (mkParams (k' + 1) (prefixSum k')).y1 + prefixSum k' + 3 at hy2_hi
      change (mkParams (k' + 1) (prefixSum k')).zR ≤ (mkParams (k' + 1) (prefixSum k')).y1 + (mkParams (k' + 1) (prefixSum k')).y2 + prefixSum k' + 3 at hzr_hi
      change 12 * (prefixSum k' + 10) ≤ (mkParams (k' + 1) (prefixSum k')).M at h12
      omega
    have hM1 : (paramsAt (k' + 1)).M - 1 ∈ blockSet (paramsAt (k' + 1)) := by
      simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    have hM2 : (paramsAt (k' + 1)).M - 2 ∈ blockSet (paramsAt (k' + 1)) := by
      simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      exact Or.inl (Or.inr ⟨⟨hy2_le_M2, by omega⟩, by omega, fun h => by omega⟩)
    have hsubB : blockSet (paramsAt (k' + 1)) ⊆ prefixSet (k' + 1) := by
      rw [prefixSet_succ k' (by omega)]; exact Finset.subset_union_right
    have hpair : ({(paramsAt (k' + 1)).M - 1, (paramsAt (k' + 1)).M - 2} : Finset Nat) ⊆ prefixSet (k' + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hsubB ‹_›
    have hsum2 := Finset.sum_le_sum_of_subset (f := fun y => y) hpair
    rw [Finset.sum_pair (by omega), ← prefixSum_eq (k' + 1)] at hsum2
    exact ⟨hS_y1, by omega, hkm, h12⟩

lemma params_M_strictMono {k : Nat} (hk : 2 ≤ k) :
    (paramsAt k).M < (paramsAt (k + 1)).M := by
  have h1 := (prefixSum_le_params_M k hk).2.1
  have h2 := (prefixSum_le_params_M (k + 1) (by omega)).2.2.2
  simp only [Nat.add_sub_cancel] at h2
  omega

/-- The infinite set `A* = ⋃ k, prefixSet k`. -/
def A_set : Set Nat := {x | ∃ k, x ∈ prefixSet k}

lemma A_set_infinite : A_set.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  intro ⟨B, hB⟩
  let k := max 2 (3 * B + 3)
  have hk : 2 ≤ k := le_max_left _ _
  have hS : 1 ≤ prefixSum (k - 1) := prefixSum_pos (by omega)
  have hkm : k * prefixSum (k - 1) ≤ (paramsAt k).M := (prefixSum_le_params_M k hk).2.2.1
  have hM_ge : k ≤ (paramsAt k).M := by nlinarith
  have hy1_gt : B < (paramsAt k).y1 := by
    have hdef : (paramsAt k).y1 = (paramsAt k).M / 3 + 1 := rfl
    have : 3 * B + 3 ≤ k := le_max_right _ _
    omega
  have hmem : (paramsAt k).y1 ∈ A_set := by
    refine ⟨k, ?_⟩
    rw [show k = (k - 1) + 1 by omega, prefixSet_succ (k - 1) (by omega)]
    exact Finset.mem_union_right _ (by simp [blockSet])
  have := hB hmem; omega

/-- Strict increasing enumeration of `A*`. -/
noncomputable def aSeq : Nat → Nat := Nat.nth (· ∈ A_set)

lemma aSeq_pos (n : Nat) : 1 ≤ aSeq n := by
  have hm : aSeq n ∈ A_set := Nat.nth_mem_of_infinite A_set_infinite n
  obtain ⟨k, hk⟩ := hm
  exact (stageState_props k).1 _ hk

lemma aSeq_strictMono : StrictMono aSeq := Nat.nth_strictMono A_set_infinite

lemma aSeq_range : Set.range aSeq = A_set := Nat.range_nth_of_infinite A_set_infinite

/-- Prefix downward closure: every `x ∈ A_set` with `x ≤ prefixSum k` already lies in `prefixSet k`. -/
lemma mem_prefixSet_of_le {k x : Nat} (hk : 1 ≤ k) (hx : x ∈ A_set) (hle : x ≤ (paramsAt (k + 1)).y1 - 1) :
    x ∈ prefixSet k := by
  classical
  have h_ex : ∃ r, x ∈ prefixSet r := hx
  have hxr : x ∈ prefixSet (Nat.find h_ex) := Nat.find_spec h_ex
  have hmin : ∀ s, s < Nat.find h_ex → x ∉ prefixSet s := fun s hs => Nat.find_min h_ex hs
  generalize Nat.find h_ex = r at hxr hmin
  by_cases hrk : r ≤ k
  · exact prefixSet_mono hrk hxr
  · exfalso
    have hr_ge : k + 1 ≤ r := by omega
    have hnot : x ∉ prefixSet (r - 1) := hmin (r - 1) (by omega)
    have hx_ge : (paramsAt r).y1 ≤ x := by
      cases r with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero => omega
        | succ r'' =>
          have hxr' : x ∈ prefixSet (r'' + 1) ∪ blockSet (paramsAt (r'' + 2)) := by
            rw [← prefixSet_succ (r'' + 1) (by omega)]; exact hxr
          have hxB := (Finset.mem_union.mp hxr').resolve_left hnot
          have hpr := mkParams_props (k := r'' + 2) (S := prefixSum (r'' + 1)) (by omega)
            (prefixSum_pos (by omega))
          rcases hpr with ⟨_, _, _, _, _, _, _, _, _, _, hy1S_y2, _, hy2_mid, _, _, hmid_zl, hzr_lo, _, hzr_M, hmid_lt, _⟩
          exact (mem_blockSet_bounds (by omega) hy2_mid hmid_lt hmid_zl (by omega) hzr_M hxB).1
    have hmin_ge : ∀ s, k + 1 ≤ s → (paramsAt (k + 1)).y1 ≤ (paramsAt s).y1 := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih =>
        have hlt := params_M_strictMono (k := t) (by omega)
        have : (paramsAt t).y1 = (paramsAt t).M / 3 + 1 := rfl
        have : (paramsAt (t + 1)).y1 = (paramsAt (t + 1)).M / 3 + 1 := rfl
        omega
    have hy1_pos : 1 ≤ (paramsAt (k + 1)).y1 := by change 1 ≤ (paramsAt (k + 1)).M / 3 + 1; omega
    have hbound := hmin_ge r hr_ge
    omega

/-- **Theorem 1: `aSeq` is strictly `Erdos839V2.SumOfConsecutiveFree`.** -/
theorem aSeq_socf : Erdos839V2.SumOfConsecutiveFree aSeq := by
  intro i j k hjk hki heq
  by_cases hje : j = k
  · subst hje
    simp only [Finset.Icc_self, Finset.sum_singleton] at heq
    exact ne_of_gt (aSeq_strictMono hki) heq
  · have hlt_jk : j < k := lt_of_le_of_ne hjk hje
    have hmem_i : aSeq i ∈ A_set := Nat.nth_mem_of_infinite A_set_infinite i
    obtain ⟨K, hKi⟩ := hmem_i
    have hK_ge1 : 1 ≤ K := by
      cases K with
      | zero => simp [prefixSet, stageState] at hKi
      | succ K' => omega
    have hle_i : aSeq i ≤ (paramsAt (K + 1)).y1 - 1 := by
      have h1 := (prefixSum_le_params_M (K + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at h1
      have h2 : aSeq i ≤ prefixSum K := by
        rw [prefixSum_eq K]
        exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hKi
      omega
    have hIcc_eq : Finset.Icc (aSeq j) (aSeq k) ∩ prefixSet K = (Finset.Icc j k).image aSeq := by
      ext x; constructor
      · intro hx
        obtain ⟨hxI, hxK⟩ := Finset.mem_inter.mp hx
        have hxA : x ∈ A_set := ⟨K, hxK⟩
        rw [← aSeq_range] at hxA
        obtain ⟨l, rfl⟩ := hxA
        have hl1 : j ≤ l := by
          by_contra hlt; push_neg at hlt
          have := aSeq_strictMono hlt
          have := (Finset.mem_Icc.mp hxI).1; omega
        have hl2 : l ≤ k := by
          by_contra hgt; push_neg at hgt
          have := aSeq_strictMono hgt
          have := (Finset.mem_Icc.mp hxI).2; omega
        exact Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hl2⟩, rfl⟩
      · intro hx
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
        have hlI := Finset.mem_Icc.mp hl
        have h1 : aSeq j ≤ aSeq l := aSeq_strictMono.monotone hlI.1
        have h2 : aSeq l ≤ aSeq k := aSeq_strictMono.monotone hlI.2
        have h3 : aSeq l ≤ aSeq i := aSeq_strictMono.monotone (by omega)
        exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
          mem_prefixSet_of_le hK_ge1 (Nat.nth_mem_of_infinite A_set_infinite l) (by omega)⟩
    have hcard : 2 ≤ (Finset.Icc (aSeq j) (aSeq k) ∩ prefixSet K).card := by
      rw [hIcc_eq, Finset.card_image_of_injective _ aSeq_strictMono.injective, Nat.card_Icc]
      omega
    have hsum_eq : ∑ x ∈ Finset.Icc (aSeq j) (aSeq k) ∩ prefixSet K, x = ∑ l ∈ Finset.Icc j k, aSeq l := by
      rw [hIcc_eq, Finset.sum_image (fun a _ b _ h => aSeq_strictMono.injective h)]
    exact (stageState_props K).2.2.2 (aSeq j) (aSeq k) hcard
      (by change ∑ x ∈ Finset.Icc (aSeq j) (aSeq k) ∩ prefixSet K, x ∈ prefixSet K; rw [hsum_eq, ← heq]; exact hKi)

/-- **Theorem 2: Lower asymptotic density is `0` along `b_k = (paramsAt k).y1`.** -/
theorem aSeq_lower_subseq_zero (k : Nat) (hk : 2 ≤ k) :
    Erdos839V2.partialDensity A_set Set.univ (paramsAt k).y1 ≤ (3 : ℝ) / (k : ℝ) := by
  unfold Erdos839V2.partialDensity
  simp only [Set.inter_univ, Set.univ_inter]
  have hS_lt : prefixSum (k - 1) < (paramsAt k).y1 := (prefixSum_le_params_M k hk).1
  have hkm : k * prefixSum (k - 1) ≤ (paramsAt k).M := (prefixSum_le_params_M k hk).2.2.1
  have hsub : A_set ∩ Set.Iio (paramsAt k).y1 ⊆ (prefixSet (k - 1) : Set Nat) := by
    intro x ⟨hxA, hxlt⟩
    refine mem_prefixSet_of_le (by omega) hxA ?_
    rw [show k - 1 + 1 = k by omega]
    simp only [Set.mem_Iio] at hxlt; omega
  have hncard_le : (A_set ∩ Set.Iio (paramsAt k).y1).ncard ≤ prefixSum (k - 1) := by
    have h1 := Set.ncard_le_ncard hsub (prefixSet (k - 1)).finite_toSet
    rw [Set.ncard_coe_finset] at h1
    have h2 : (prefixSet (k - 1)).card ≤ prefixSum (k - 1) := by
      rw [prefixSum_eq (k - 1)]
      calc (prefixSet (k - 1)).card = ∑ _x ∈ prefixSet (k - 1), 1 := by simp
        _ ≤ ∑ x ∈ prefixSet (k - 1), x := Finset.sum_le_sum fun x hx => (stageState_props (k - 1)).1 x hx
    exact le_trans h1 h2
  have hden : (Set.Iio (paramsAt k).y1 : Set Nat).ncard = (paramsAt k).y1 := by
    rw [show (Set.Iio (paramsAt k).y1 : Set Nat) = (Finset.range (paramsAt k).y1 : Set Nat) by ext x; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  rw [hden]
  have hy1_pos : (0 : ℝ) < ((paramsAt k).y1 : ℝ) := by
    have : 0 < (paramsAt k).y1 := by change 0 < (paramsAt k).M / 3 + 1; omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_div_iff₀ hy1_pos hk_pos]
  have h3y1 : (paramsAt k).M < 3 * (paramsAt k).y1 := by
    have : (paramsAt k).y1 = (paramsAt k).M / 3 + 1 := rfl; omega
  have hnat : (A_set ∩ Set.Iio (paramsAt k).y1).ncard * k ≤ 3 * (paramsAt k).y1 := by
    calc _ ≤ prefixSum (k - 1) * k := Nat.mul_le_mul_right k hncard_le
      _ = k * prefixSum (k - 1) := by ring
      _ ≤ (paramsAt k).M := hkm
      _ ≤ 3 * (paramsAt k).y1 := le_of_lt h3y1
  exact_mod_cast hnat

private lemma log_ratio_bound_1 (k S M y2 : Nat) (hk : 2 ≤ k) (hS : 1 ≤ S)
    (hkm : k * S ≤ M) (hM : 1 ≤ M) (hy2 : 3 * (y2 + 3) ≤ M + 3 * (S + 7)) :
    Real.log ((y2 + 3 : Nat) : ℝ) - Real.log ((M : ℝ) / 3) ≤ 24 / (k : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hkSR : (k : ℝ) * (S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkm
  have hpos : (0 : ℝ) < ((y2 + 3 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < y2 + 3)
  have hM3_pos : (0 : ℝ) < (M : ℝ) / 3 := by linarith only [hMR]
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hpos hM3_pos)
  rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hM3_pos)] at hdiv
  have hy2_R : 3 * ((y2 + 3 : Nat) : ℝ) ≤ (M : ℝ) + 3 * ((S : ℝ) + 7) := by exact_mod_cast hy2
  have hfrac : ((y2 + 3 : Nat) : ℝ) / ((M : ℝ) / 3) - 1 ≤ 24 / (k : ℝ) := by
    rw [div_sub_one (ne_of_gt hM3_pos), div_le_div_iff₀ hM3_pos hkR]
    nlinarith only [hy2_R, hSR, hkSR, hkR]
  exact le_trans hdiv hfrac

private lemma log_ratio_bound_2 (k S M zL zR : Nat) (hk : 2 ≤ k) (hS : 1 ≤ S)
    (hkm : k * S ≤ M) (hM : 1 ≤ M) (hzL : 2 * M ≤ 3 * zL) (hdiff : zR + 3 ≤ zL + S + 8) :
    Real.log ((zR + 3 : Nat) : ℝ) - Real.log (zL : ℝ) ≤ 14 / (k : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hkSR : (k : ℝ) * (S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkm
  have hzL_posR : (0 : ℝ) < (zL : ℝ) := by exact_mod_cast (by omega : 0 < zL)
  have hpos : (0 : ℝ) < ((zR + 3 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < zR + 3)
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hpos hzL_posR)
  rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hzL_posR)] at hdiv
  have hdiffR : ((zR + 3 : Nat) : ℝ) ≤ (zL : ℝ) + (S : ℝ) + 8 := by exact_mod_cast hdiff
  have hzL_R : 2 * (M : ℝ) ≤ 3 * (zL : ℝ) := by exact_mod_cast hzL
  have hfrac : ((zR + 3 : Nat) : ℝ) / (zL : ℝ) - 1 ≤ 14 / (k : ℝ) := by
    rw [div_sub_one (ne_of_gt hzL_posR), div_le_div_iff₀ hzL_posR hkR]
    nlinarith only [hdiffR, hzL_R, hSR, hkSR, hkR]
  exact le_trans hdiv hfrac

private lemma log_ratio_bound_3 (k S M midLo : Nat) (hk : 2 ≤ k) (hS : 1 ≤ S)
    (hkm : k * S ≤ M) (hM : 1 ≤ M) (hmid : 2 * (midLo + 3) = M + 12) :
    Real.log ((midLo + 3 : Nat) : ℝ) - Real.log ((M : ℝ) / 2) ≤ 12 / (k : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hkSR : (k : ℝ) * (S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkm
  have hpos : (0 : ℝ) < ((midLo + 3 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < midLo + 3)
  have hM2_pos : (0 : ℝ) < (M : ℝ) / 2 := by linarith only [hMR]
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hpos hM2_pos)
  rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hM2_pos)] at hdiv
  have hmid_R : 2 * ((midLo + 3 : Nat) : ℝ) = (M : ℝ) + 12 := by exact_mod_cast hmid
  have hfrac : ((midLo + 3 : Nat) : ℝ) / ((M : ℝ) / 2) - 1 ≤ 12 / (k : ℝ) := by
    rw [div_sub_one (ne_of_gt hM2_pos), div_le_div_iff₀ hM2_pos hkR]
    nlinarith only [hmid_R, hSR, hkSR, hkR]
  exact le_trans hdiv hfrac

private lemma block_sum_ge_five_aps (p : BlockParams) (S : Nat) (hS_pos : 1 ≤ S)
    (h18 : 18 ∣ p.M) (h12 : 12 * (S + 10) ≤ p.M)
    (hy1_def : p.y1 = p.M / 3 + 1)
    (hy2_hi : p.y2 ≤ p.y1 + S + 3)
    (hzl_hi : p.zL ≤ p.y1 + p.y2)
    (hzr_lo : p.y1 + p.y2 + S < p.zR) (hzr_hi : p.zR ≤ p.y1 + p.y2 + S + 3)
    (hzr_M : p.zR ≤ p.M) :
    (∑ x ∈ (Finset.Icc p.y2 p.zL).filter (fun x => x % 3 = 1), (1 : ℝ) / (x : ℝ)) +
    (∑ x ∈ (Finset.Icc p.y2 p.zL).filter (fun x => x % 3 = 2), (1 : ℝ) / (x : ℝ)) +
    (∑ x ∈ (Finset.Icc p.zR p.M).filter (fun x => x % 3 = 1), (1 : ℝ) / (x : ℝ)) +
    (∑ x ∈ (Finset.Icc p.zR p.M).filter (fun x => x % 3 = 2), (1 : ℝ) / (x : ℝ)) +
    (∑ x ∈ (Finset.Icc p.midLo p.midHi).filter (fun x => x % 3 = 0), (1 : ℝ) / (x : ℝ)) ≤
    ∑ x ∈ blockSet p, (1 : ℝ) / (x : ℝ) := by
  have hM_def : 18 * (p.M / 18) = p.M := by obtain ⟨t, ht⟩ := h18; omega
  let F1 := (Finset.Icc p.y2 p.zL).filter (fun x => x % 3 = 1)
  let F2 := (Finset.Icc p.y2 p.zL).filter (fun x => x % 3 = 2)
  let F3 := (Finset.Icc p.zR p.M).filter (fun x => x % 3 = 1)
  let F4 := (Finset.Icc p.zR p.M).filter (fun x => x % 3 = 2)
  let F5 := (Finset.Icc p.midLo p.midHi).filter (fun x => x % 3 = 0)
  have hsub_all : F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ⊆ blockSet p := by
    intro x hx
    simp only [Finset.mem_union, F1, F2, F3, F4, F5, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases hx with (((⟨⟨a, b⟩, hm⟩ | ⟨⟨a, b⟩, hm⟩) | ⟨⟨a, b⟩, hm⟩) | ⟨⟨a, b⟩, hm⟩) | ⟨⟨a, b⟩, hm⟩
    · exact Or.inl (Or.inr ⟨⟨a, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨a, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨by omega, b⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨by omega, b⟩, by omega, fun h => by omega⟩)
    · exact Or.inr ⟨⟨a, b⟩, hm⟩
  have hdj_pair : ∀ A B : Finset Nat, (∀ x ∈ A, ∀ y ∈ B, x ≠ y) → Disjoint A B := fun A B h =>
    Finset.disjoint_left.mpr fun x hxA hxB => h x hxA x hxB rfl
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Nat => (1 : ℝ) / (x : ℝ)) hsub_all (fun _ _ _ => by positivity)
  rw [Finset.sum_union (hdj_pair _ _ fun x hx y hy heq => by
        subst heq; simp only [Finset.mem_union, F1, F2, F3, F4, F5, Finset.mem_filter] at hx hy; omega),
      Finset.sum_union (hdj_pair _ _ fun x hx y hy heq => by
        subst heq; simp only [Finset.mem_union, F1, F2, F3, F4, Finset.mem_filter, Finset.mem_Icc] at hx hy; omega),
      Finset.sum_union (hdj_pair _ _ fun x hx y hy heq => by
        subst heq; simp only [Finset.mem_union, F1, F2, F3, Finset.mem_filter, Finset.mem_Icc] at hx hy; omega),
      Finset.sum_union (hdj_pair _ _ fun x hx y hy heq => by
        subst heq; simp only [F1, F2, Finset.mem_filter] at hx hy; omega)] at hu
  exact hu

lemma block_recip_sum_ge_aux (p : BlockParams) (k S : Nat) (hk : 2 ≤ k) (hS_pos : 1 ≤ S)
    (h18 : 18 ∣ p.M) (hkm : k * S ≤ p.M) (h12 : 12 * (S + 10) ≤ p.M)
    (hy1_def : p.y1 = p.M / 3 + 1) (hmidLo_def : p.midLo = p.M / 2 + 3) (hmidHi_def : p.midHi = 2 * p.M / 3)
    (hy2_hi : p.y2 ≤ p.y1 + S + 3)
    (hzl_lo : p.y1 + p.y2 - 2 ≤ p.zL) (hzl_hi : p.zL ≤ p.y1 + p.y2) (hmid_zl : p.midHi < p.zL)
    (hzr_lo : p.y1 + p.y2 + S < p.zR) (hzr_hi : p.zR ≤ p.y1 + p.y2 + S + 3)
    (hzr_M : p.zR ≤ p.M) (hmid_lt : p.midLo < p.midHi) :
    (2 / 3 : ℝ) * Real.log 3 + (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) - 30 / (k : ℝ) ≤
      ∑ x ∈ blockSet p, (1 : ℝ) / (x : ℝ) := by
  have hM_def : 18 * (p.M / 18) = p.M := by obtain ⟨t, ht⟩ := h18; omega
  have hM_pos : 1 ≤ p.M := by omega
  have h1 := ap_recip_sum_ge p.y2 p.zL 1 (by omega) (by omega) (by omega)
  have h2 := ap_recip_sum_ge p.y2 p.zL 2 (by omega) (by omega) (by omega)
  have h3 := ap_recip_sum_ge p.zR p.M 1 (by omega) (by omega) (by omega)
  have h4 := ap_recip_sum_ge p.zR p.M 2 (by omega) (by omega) (by omega)
  have h5 := ap_recip_sum_ge p.midLo p.midHi 0 (by omega) (by omega) (by omega)
  have hsum_ge5 := block_sum_ge_five_aps p S hS_pos h18 h12 hy1_def
    hy2_hi hzl_hi hzr_lo hzr_hi hzr_M
  have hMR : (0 : ℝ) < (p.M : ℝ) := by exact_mod_cast hM_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hR1 := log_ratio_bound_1 k S p.M p.y2 hk hS_pos hkm hM_pos (by omega)
  have hR2 := log_ratio_bound_2 k S p.M p.zL p.zR hk hS_pos hkm hM_pos (by omega) (by omega)
  have hR3 := log_ratio_bound_3 k S p.M p.midLo hk hS_pos hkm hM_pos (by omega)
  have hlog3 : Real.log (p.M : ℝ) - Real.log ((p.M : ℝ) / 3) = Real.log 3 := by
    rw [Real.log_div (ne_of_gt hMR) (by norm_num)]; ring
  have hlog43 : Real.log (p.midHi : ℝ) - Real.log ((p.M : ℝ) / 2) = Real.log (4 / 3 : ℝ) := by
    have hmh_nat : 3 * p.midHi = 2 * p.M := by omega
    have hmh_R : 3 * (p.midHi : ℝ) = 2 * (p.M : ℝ) := by exact_mod_cast hmh_nat
    have hmh : (p.midHi : ℝ) = 2 * (p.M : ℝ) / 3 := by linarith only [hmh_R]
    have hne1 : (2 * (p.M : ℝ) / 3) ≠ 0 := by linarith only [hMR]
    have hne2 : ((p.M : ℝ) / 2) ≠ 0 := by linarith only [hMR]
    rw [hmh, ← Real.log_div hne1 hne2]
    congr 1; field_simp [ne_of_gt hMR]; norm_num
  have h30 : (2 / 3 : ℝ) * (24 / (k : ℝ)) + (2 / 3 : ℝ) * (14 / (k : ℝ)) + (1 / 3 : ℝ) * (12 / (k : ℝ)) ≤ 30 / (k : ℝ) := by
    have hlhs : (2 / 3 : ℝ) * (24 / (k : ℝ)) + (2 / 3 : ℝ) * (14 / (k : ℝ)) + (1 / 3 : ℝ) * (12 / (k : ℝ)) = (88 / 3 : ℝ) / (k : ℝ) := by ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hkR)
  linarith only [h1, h2, h3, h4, h5, hsum_ge5, hR1, hR2, hR3, hlog3, hlog43, h30]

/-- Block reciprocal-sum lower bound:
    `∑_{x ∈ blockSet (paramsAt k)} 1/x ≥ (2/3) log 3 + (1/3) log (4/3) - 30 / k`. -/
lemma block_recip_sum_ge (k : Nat) (hk : 2 ≤ k) :
    (2 / 3 : ℝ) * Real.log 3 + (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) - 30 / (k : ℝ) ≤
      ∑ x ∈ blockSet (paramsAt k), (1 : ℝ) / (x : ℝ) := by
  have hpr := mkParams_props (k := k) (S := prefixSum (k - 1)) hk (prefixSum_pos (by omega))
  exact block_recip_sum_ge_aux (paramsAt k) k (prefixSum (k - 1)) hk (prefixSum_pos (by omega))
    hpr.1 hpr.2.1 hpr.2.2.1 rfl rfl rfl
    hpr.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Pure-`Nat` proof that `(119/100) * log 2 < (2/3) * log 3 + (1/3) * log (4/3)`. -/
lemma recip_const_gt_119 :
    (119 / 100 : ℝ) * Real.log 2 < (2 / 3 : ℝ) * Real.log 3 + (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) := by
  have hpow : (2 : Nat) ^ 157 < 3 ^ 100 := by decide
  have hpowR : ((2 : ℝ) ^ 157) < (3 : ℝ) ^ 100 := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 157) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h43]; push_cast at hlog; linarith

/-- **Theorem 3: The reciprocal sum of `aSeq` diverges to `+∞`.** -/
theorem aSeq_recip_diverges :
    ∀ C : ℝ, ∃ N : Nat, C < ∑ n ∈ Finset.range N, (1 : ℝ) / (aSeq n : ℝ) := by
  -- Use `block_recip_sum_ge`: for all `k ≥ 90`, each block adds at least `1/3`!
  have hc_pos : (1 / 3 : ℝ) < (2 / 3 : ℝ) * Real.log 3 + (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) - 30 / 90 := by
    have h1 := recip_const_gt_119
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  have hblock_ge : ∀ k, 90 ≤ k → (1 / 3 : ℝ) ≤ ∑ x ∈ blockSet (paramsAt k), (1 : ℝ) / (x : ℝ) := by
    intro k hk
    have hb := block_recip_sum_ge k (by omega)
    have hdiv : 30 / (k : ℝ) ≤ 30 / 90 := by
      have hkR : (90 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkR
    linarith
  have hpref_grow : ∀ m : Nat, (m : ℝ) / 3 ≤ ∑ x ∈ prefixSet (90 + m), (1 : ℝ) / (x : ℝ) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_div]
      exact Finset.sum_nonneg fun _ _ => by positivity
    | succ m ih =>
      have hk : 90 ≤ 90 + m + 1 := by omega
      have hS := prefixSum_pos (k := 90 + m) (by omega)
      have hpr := mkParams_props (k := 90 + m + 1) (S := prefixSum (90 + m)) (by omega) hS
      rcases hpr with ⟨_, _, _, _, _, _, _, _, _, hS_y1, _, _, hy2_mid, _, _, hmid_zl, _, _, hzr_M, hmid_lt, _⟩
      have hdisj : Disjoint (prefixSet (90 + m)) (blockSet (paramsAt (90 + m + 1))) := by
        rw [Finset.disjoint_left]; intro x hxP hxB
        have h1 : x ≤ prefixSum (90 + m) := by
          rw [prefixSum_eq (90 + m)]
          exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hxP
        have h2 := (mem_blockSet_bounds (by omega) hy2_mid hmid_lt hmid_zl (by omega) hzr_M hxB).1
        omega
      have heq : prefixSet (90 + (m + 1)) = prefixSet (90 + m) ∪ blockSet (paramsAt (90 + m + 1)) := by
        rw [show 90 + (m + 1) = (90 + m) + 1 by omega]; exact prefixSet_succ (90 + m) (by omega)
      rw [heq, Finset.sum_union hdisj]
      have hb := hblock_ge (90 + m + 1) hk
      push_cast; linarith
  intro C
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * max C 0)
  have hsum_m : C < ∑ x ∈ prefixSet (90 + m), (1 : ℝ) / (x : ℝ) := by
    have := hpref_grow m
    have hmc : max C 0 < (m : ℝ) / 3 := by linarith
    have : C ≤ max C 0 := le_max_left _ _
    linarith
  let K := 90 + m
  let N := prefixSum K + 1
  have hsub : prefixSet K ⊆ (Finset.range N).image aSeq := by
    intro x hx
    have hxA : x ∈ A_set := ⟨K, hx⟩
    rw [← aSeq_range] at hxA
    obtain ⟨idx, rfl⟩ := hxA
    have hidx_le : idx < N := by
      have h1 : aSeq idx ≤ prefixSum K := by
        rw [prefixSum_eq K]
        exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hmono : ∀ n, n + 1 ≤ aSeq n := by
        intro n; induction n with
        | zero => exact aSeq_pos 0
        | succ n ihn =>
          have hlt : aSeq n < aSeq (n + 1) := aSeq_strictMono (Nat.lt_succ_self n)
          omega
      have h2 := hmono idx
      omega
    exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx_le, rfl⟩
  refine ⟨N, ?_⟩
  have hsum_img : ∑ x ∈ (Finset.range N).image aSeq, (1 : ℝ) / (x : ℝ) =
      ∑ n ∈ Finset.range N, (1 : ℝ) / (aSeq n : ℝ) :=
    Finset.sum_image (fun a _ b _ h => aSeq_strictMono.injective h)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Nat => (1 : ℝ) / (x : ℝ)) hsub (fun _ _ _ => by positivity)
  rw [hsum_img] at hle
  linarith

private lemma block_card_lb_aux (p : BlockParams) (S : Nat) (hS : 1 ≤ S)
    (h18 : 18 ∣ p.M) (h12 : 12 * (S + 10) ≤ p.M)
    (hy1_def : p.y1 = p.M / 3 + 1) (hmidLo_def : p.midLo = p.M / 2 + 3) (hmidHi_def : p.midHi = 2 * p.M / 3)
    (hy2_hi : p.y2 ≤ p.y1 + S + 3)
    (hzl_lo : p.y1 + p.y2 - 2 ≤ p.zL) (hzl_hi : p.zL ≤ p.y1 + p.y2)
    (hzr_lo : p.y1 + p.y2 + S < p.zR) (hzr_hi : p.zR ≤ p.y1 + p.y2 + S + 3)
    (hzr_M : p.zR ≤ p.M) :
    p.M ≤ 2 * (blockSet p).card + 4 * S + 30 := by
  obtain ⟨t, ht⟩ := h18
  let Q1 := Finset.Ico (p.y2 / 3 + 1) (p.zL / 3)
  let Q2 := Finset.Ico (p.zR / 3 + 1) (p.M / 3)
  let Q3 := Finset.Icc (p.midLo / 3) (p.midHi / 3)
  let f1 : Nat → Nat := fun q => 3 * q + 1
  let f2 : Nat → Nat := fun q => 3 * q + 2
  let f0 : Nat → Nat := fun q => 3 * q
  let U := Q1.image f1 ∪ Q1.image f2 ∪ Q2.image f1 ∪ Q2.image f2 ∪ Q3.image f0
  have hsub : U ⊆ blockSet p := by
    intro x hx
    simp only [U, Finset.mem_union, Finset.mem_image, Q1, Q2, Q3, Finset.mem_Ico, Finset.mem_Icc, f1, f2, f0] at hx
    simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases hx with (((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega, fun h => by omega⟩)
    · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
  have hdj : ∀ A B : Finset Nat, (∀ x ∈ A, ∀ y ∈ B, x ≠ y) → Disjoint A B := fun A B h =>
    Finset.disjoint_left.mpr fun x hxA hxB => h x hxA x hxB rfl
  have hcardU : U.card = 2 * Q1.card + 2 * Q2.card + Q3.card := by
    have c1 : (Q1.image f1).card = Q1.card := Finset.card_image_of_injective _ fun a b h => by dsimp [f1] at h; omega
    have c2 : (Q1.image f2).card = Q1.card := Finset.card_image_of_injective _ fun a b h => by dsimp [f2] at h; omega
    have c3 : (Q2.image f1).card = Q2.card := Finset.card_image_of_injective _ fun a b h => by dsimp [f1] at h; omega
    have c4 : (Q2.image f2).card = Q2.card := Finset.card_image_of_injective _ fun a b h => by dsimp [f2] at h; omega
    have c5 : (Q3.image f0).card = Q3.card := Finset.card_image_of_injective _ fun a b h => by dsimp [f0] at h; omega
    dsimp only [U]
    rw [Finset.card_union_of_disjoint (hdj _ _ fun x hx y hy heq => by
          subst heq; simp only [Finset.mem_union, Finset.mem_image, f1, f2, f0] at hx hy; omega),
        Finset.card_union_of_disjoint (hdj _ _ fun x hx y hy heq => by
          subst heq; simp only [Finset.mem_union, Finset.mem_image, Q1, Q2, Finset.mem_Ico, f1, f2] at hx hy; omega),
        Finset.card_union_of_disjoint (hdj _ _ fun x hx y hy heq => by
          subst heq; simp only [Finset.mem_union, Finset.mem_image, Q1, Q2, Finset.mem_Ico, f1, f2] at hx hy; omega),
        Finset.card_union_of_disjoint (hdj _ _ fun x hx y hy heq => by
          subst heq; simp only [Finset.mem_image, f1, f2] at hx hy; omega)]
    rw [c1, c2, c3, c4, c5]; omega
  have hle_B : U.card ≤ (blockSet p).card := Finset.card_le_card hsub
  have hQ1 : Q1.card = p.zL / 3 - (p.y2 / 3 + 1) := by simp [Q1]
  have hQ2 : Q2.card = p.M / 3 - (p.zR / 3 + 1) := by simp [Q2]
  have hQ3 : Q3.card = p.midHi / 3 + 1 - p.midLo / 3 := by simp [Q3]
  omega

/-- **Theorem 4: Upper asymptotic density is `≥ 1/2` along `x_k = (paramsAt k).M + 1`.** -/
theorem aSeq_upperDensity_ge_half (k : Nat) (hk : 2 ≤ k) :
    (1 / 2 : ℝ) - 18 / (k : ℝ) ≤
      Erdos839V2.partialDensity A_set Set.univ ((paramsAt k).M + 1) := by
  have hS : 1 ≤ prefixSum (k - 1) := prefixSum_pos (by omega)
  have hpr := mkParams_props (k := k) (S := prefixSum (k - 1)) hk hS
  have h18 : 18 ∣ (paramsAt k).M := hpr.1
  have hkm : k * prefixSum (k - 1) ≤ (paramsAt k).M := hpr.2.1
  have h12 : 12 * (prefixSum (k - 1) + 10) ≤ (paramsAt k).M := hpr.2.2.1
  have hy2_mid := hpr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hy1_lt_y2 : (paramsAt k).y1 < (paramsAt k).y2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hpr.2.2.2.2.2.2.2.2.2.2.1
  have hmid_zl := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzl_lt_zr : (paramsAt k).zL < (paramsAt k).zR :=
    lt_of_le_of_lt hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (lt_of_le_of_lt (Nat.le_add_right _ _) hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hzr_M := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmid_lt := hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcard_lb := block_card_lb_aux (paramsAt k) (prefixSum (k - 1)) hS h18 h12 rfl rfl rfl
    hpr.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hzr_M
  have hsub : (blockSet (paramsAt k) : Set Nat) ⊆ A_set ∩ Set.Iio ((paramsAt k).M + 1) := by
    intro x hx
    refine ⟨⟨k, ?_⟩, ?_⟩
    · have hk_eq : (k - 1) + 1 = k := by omega
      have hmem : x ∈ prefixSet ((k - 1) + 1) := by
        rw [prefixSet_succ (k - 1) (by omega)]
        exact Finset.mem_union_right _ (by rwa [hk_eq])
      rwa [hk_eq] at hmem
    · have hleM := (mem_blockSet_bounds (le_of_lt hy1_lt_y2) hy2_mid hmid_lt hmid_zl hzl_lt_zr hzr_M hx).2
      exact Nat.lt_succ_of_le hleM
  have hncard_ge : (blockSet (paramsAt k)).card ≤ (A_set ∩ Set.Iio ((paramsAt k).M + 1)).ncard := by
    have hfin : (A_set ∩ Set.Iio ((paramsAt k).M + 1)).Finite :=
      (Set.finite_Iio _).subset Set.inter_subset_right
    have := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_coe_finset] at this
  unfold Erdos839V2.partialDensity
  simp only [Set.inter_univ, Set.univ_inter]
  have hden : (Set.Iio ((paramsAt k).M + 1) : Set Nat).ncard = (paramsAt k).M + 1 := by
    rw [show (Set.Iio ((paramsAt k).M + 1) : Set Nat) = (Finset.range ((paramsAt k).M + 1) : Set Nat) by ext x; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  rw [hden]
  have hM_pos : (0 : ℝ) < (((paramsAt k).M + 1 : Nat) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcard_R : ((paramsAt k).M : ℝ) ≤ 2 * ((A_set ∩ Set.Iio ((paramsAt k).M + 1)).ncard : ℝ) + 4 * (prefixSum (k - 1) : ℝ) + 30 := by
    exact_mod_cast (le_trans hcard_lb (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hncard_ge) _) _))
  have hkm_R : (k : ℝ) * (prefixSum (k - 1) : ℝ) ≤ ((paramsAt k).M : ℝ) := by exact_mod_cast hkm
  have hSR : (1 : ℝ) ≤ (prefixSum (k - 1) : ℝ) := by exact_mod_cast hS
  rw [le_div_iff₀ hM_pos]
  push_cast
  have hkey : (4 * (prefixSum (k - 1) : ℝ) + 31) * (k : ℝ) ≤ 36 * (((paramsAt k).M : ℝ) + 1) := by
    nlinarith only [hkm_R, hSR, hk_pos]
  have : ((1 / 2 : ℝ) - 18 / (k : ℝ)) * (((paramsAt k).M : ℝ) + 1) =
      (((paramsAt k).M : ℝ) + 1) / 2 - 18 * (((paramsAt k).M : ℝ) + 1) / (k : ℝ) := by ring
  rw [this]
  have hdiv_le : (4 * (prefixSum (k - 1) : ℝ) + 31) / 2 ≤ 18 * (((paramsAt k).M : ℝ) + 1) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith only [hkey]
  linarith only [hcard_R, hdiv_le]

private lemma partialDensity_nonneg (S : Set Nat) (b : Nat) :
    0 ≤ Erdos839V2.partialDensity S Set.univ b := by
  unfold Erdos839V2.partialDensity; positivity

private lemma partialDensity_le_one (S : Set Nat) (b : Nat) :
    Erdos839V2.partialDensity S Set.univ b ≤ 1 := by
  unfold Erdos839V2.partialDensity
  have hle : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (Set.univ ∩ Set.Iio b).ncard :=
    Set.ncard_le_ncard (fun _ hx => ⟨Set.mem_univ _, hx.2⟩) ((Set.finite_Iio b).subset Set.inter_subset_right)
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- **Theorem 5: Upstream `Erdos839V2.upperDensity (Set.range aSeq) ≥ 1/2`.** -/
theorem aSeq_upperDensity_ge_half_limsup :
    (1 / 2 : ℝ) ≤ Erdos839V2.upperDensity (Set.range aSeq) := by
  rw [aSeq_range]
  unfold Erdos839V2.upperDensity
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => partialDensity_le_one A_set b))⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsub : (1 / 2 : ℝ) - ε ≤ atTop.limsup (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) := by
    refine Filter.le_limsup_of_frequently_le ?_ hbdd
    rw [Filter.frequently_atTop]
    intro B
    obtain ⟨k0, hk0⟩ := exists_nat_gt (18 / ε)
    let k := max 2 (max B k0)
    have hk2 : 2 ≤ k := le_max_left _ _
    have hkB : B ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hkk0 : k0 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have hkm : k ≤ (paramsAt k).M := by
      have h1 := (prefixSum_le_params_M k hk2).2.2.1
      have h2 := prefixSum_pos (k := k - 1) (by omega)
      nlinarith only [h1, h2]
    refine ⟨(paramsAt k).M + 1, by omega, ?_⟩
    have hpd := aSeq_upperDensity_ge_half k hk2
    have hε' : 18 / (k : ℝ) ≤ ε := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlt : 18 / ε < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast hkk0)
      rw [div_le_iff₀ hkR]
      have : 18 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hlt
      linarith only [this]
    linarith only [hpd, hε']
  linarith only [hsub]

/-- **Theorem 6: Lower asymptotic density of `Set.range aSeq` is exactly `0`.** -/
theorem aSeq_lowerDensity_eq_zero_liminf :
    atTop.liminf (fun b : Nat => Erdos839V2.partialDensity (Set.range aSeq) Set.univ b) = 0 := by
  rw [aSeq_range]
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => partialDensity_nonneg A_set b))⟩
  have hbdd_hi : atTop.IsBoundedUnder (· ≤ ·) (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun b => partialDensity_le_one A_set b))⟩
  have hge0 : (0 : ℝ) ≤ atTop.liminf (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) :=
    Filter.le_liminf_of_le (Filter.IsBoundedUnder.isCoboundedUnder_ge hbdd_hi)
      (Filter.Eventually.of_forall (fun b => partialDensity_nonneg A_set b))
  have hle0 : atTop.liminf (fun b : Nat => Erdos839V2.partialDensity A_set Set.univ b) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ hbdd_lo
    rw [Filter.frequently_atTop]
    intro B
    obtain ⟨k0, hk0⟩ := exists_nat_gt (3 / ε)
    let k := max 2 (max (3 * B) k0)
    have hk2 : 2 ≤ k := le_max_left _ _
    have hkB : 3 * B ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hkk0 : k0 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have hkm : k ≤ (paramsAt k).M := by
      have h1 := (prefixSum_le_params_M k hk2).2.2.1
      have h2 := prefixSum_pos (k := k - 1) (by omega)
      nlinarith only [h1, h2]
    have hy1_ge : B ≤ (paramsAt k).y1 := by
      have : (paramsAt k).y1 = (paramsAt k).M / 3 + 1 := rfl; omega
    refine ⟨(paramsAt k).y1, hy1_ge, ?_⟩
    have hpd := aSeq_lower_subseq_zero k hk2
    have hε' : 3 / (k : ℝ) ≤ ε := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlt : 3 / ε < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast hkk0)
      rw [div_le_iff₀ hkR]
      have : 3 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hlt
      linarith only [this]
    linarith only [hpd, hε']
  linarith only [hge0, hle0]

end Erdos839DivRecip
