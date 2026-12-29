import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCert

/-!
# General Mixed-Period Interval-Row Framework for Erdős #867 (Tight O(1) Error Term)

Proves—with ZERO `sorry`, ZERO `native_decide`, and ZERO custom axioms—that for ANY
finite list of disjoint rational interval-residue rows passing `IntervalCert`'s pure-kernel
checks (`checkRowsValid`, `checkPureRows`, `checkDisc`, `checkDepth1Only`), for ALL `N : ℕ`:
  `∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧ ρ * N - C ≤ A.card`
with `C = |type1List| + |type2List| + ∑ ((loBd + hiBd + k) / p)`!
-/

namespace Erdos867Interval

open Finset

/-- Helper replacing `List.getD_eq_getElem` in Lean 4.27. -/
lemma getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem' l d hi]; exact List.getElem_mem hi

/-! ## 1. Row Counting & Exact `O(p)` Binary-Tree Discrepancy Soundness -/

def Row.toFinset (r : Row) (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (r.un * N / r.ud) (r.vn * N / r.vd)).filter (fun x => r.bits.testBit (x % r.p) = true)

lemma Row.mem_toFinset {r : Row} {N x : ℕ} :
    x ∈ r.toFinset N ↔ r.un * N / r.ud < x ∧ x ≤ r.vn * N / r.vd ∧ r.bits.testBit (x % r.p) = true := by
  simp [Row.toFinset, Finset.mem_Ioc, and_assoc]

lemma prefMod_eq_card (bits p m : ℕ) :
    prefMod bits p m = ((Finset.Ioc 0 m).filter (fun x => bits.testBit (x % p) = true)).card := by
  induction m with
  | zero => simp [prefMod]
  | succ m ih =>
    rw [prefMod, ih]
    have hsplit : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
      ext x; simp [Finset.mem_Ioc]; omega
    have hnm : m + 1 ∉ Finset.Ioc 0 m := by simp [Finset.mem_Ioc]
    rw [hsplit, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hnm])]
    · simp

lemma prefMod_add_eq (bits p a b : ℕ) :
    prefMod bits p (a + b) = prefMod bits p a + prefRange bits p a b := by
  induction b with
  | zero => simp [prefRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, prefMod, ih, prefRange]
    omega

lemma prefRange_add (bits p lo a b : ℕ) :
    prefRange bits p lo (a + b) = prefRange bits p lo a + prefRange bits p (lo + a) b := by
  have h1 := prefMod_add_eq bits p lo (a + b)
  have h2 := prefMod_add_eq bits p lo a
  have h3 := prefMod_add_eq bits p (lo + a) b
  rw [show lo + (a + b) = (lo + a) + b by omega] at h1
  omega

lemma prefMod_add_mul_p (bits p a t : ℕ) :
    prefMod bits p (a * p + t) = a * prefMod bits p p + prefMod bits p t := by
  have hstep : ∀ q s, prefMod bits p (q * p + s) = prefMod bits p (q * p) + prefMod bits p s := by
    intro q s
    induction s with
    | zero => simp [prefMod]
    | succ s ihs =>
      rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, prefMod, ihs, prefMod]
      have hm : (q * p + s + 1) % p = (s + 1) % p := by
        rw [show q * p + s + 1 = (s + 1) + q * p by omega, Nat.add_mul_mod_self_right]
      rw [hm]; omega
  induction a with
  | zero => simp
  | succ a iha =>
    have h1 := hstep a (p + t)
    have h2 : prefMod bits p (p + t) = prefMod bits p p + prefMod bits p t := by
      simpa [one_mul] using hstep 1 t
    have h3 := hstep a t
    rw [show (a + 1) * p + t = a * p + (p + t) by ring, h1, h2]
    have hmul : (a + 1) * prefMod bits p p = a * prefMod bits p p + prefMod bits p p := by ring
    omega

lemma checkDiscTree_sound (bits p k loBd hiBd : ℕ) :
    ∀ fuel lo len c0,
      (checkDiscTree bits p k loBd hiBd fuel lo len c0).1 = true →
      (checkDiscTree bits p k loBd hiBd fuel lo len c0).2 = prefRange bits p lo len ∧
      ∀ j, lo ≤ j → j < lo + len →
        k * j ≤ p * (c0 + prefRange bits p lo (j - lo)) + loBd ∧
        p * (c0 + prefRange bits p lo (j - lo)) ≤ k * j + hiBd := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len c0 h
    simp [checkDiscTree] at h
  | succ fuel ih =>
    intro lo len c0 h
    match len with
    | 0 =>
      exact ⟨rfl, fun j h1 h2 => by omega⟩
    | 1 =>
      simp only [checkDiscTree, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, fun j h1 h2 => ?_⟩
      · simp [checkDiscTree, prefRange]
      · have hj : j = lo := by omega
        subst hj
        simpa [prefRange] using h
    | n + 2 =>
      let len := n + 2
      let half := len / 2
      have hdef : checkDiscTree bits p k loBd hiBd (fuel + 1) lo len c0 =
          (let rL := checkDiscTree bits p k loBd hiBd fuel lo half c0
           if !rL.1 then (false, 0)
           else
             let rR := checkDiscTree bits p k loBd hiBd fuel (lo + half) (len - half) (c0 + rL.2)
             (rR.1, rL.2 + rR.2)) := rfl
      rw [hdef] at h ⊢
      dsimp only at h ⊢
      cases hL : (checkDiscTree bits p k loBd hiBd fuel lo half c0).1 with
      | false =>
        simp [hL] at h
      | true =>
        simp [hL] at h
        obtain ⟨hcntL, hbdL⟩ := ih lo half c0 hL
        obtain ⟨hcntR, hbdR⟩ := ih (lo + half) (len - half)
          (c0 + (checkDiscTree bits p k loBd hiBd fuel lo half c0).2) h
        refine ⟨?_, fun j h1 h2 => ?_⟩
        · have hlen_eq : len = half + (len - half) := by omega
          calc (if (!true) = true then (false, 0)
                else ((checkDiscTree bits p k loBd hiBd fuel (lo + half) (len - half)
                  (c0 + (checkDiscTree bits p k loBd hiBd fuel lo half c0).2)).1,
                  (checkDiscTree bits p k loBd hiBd fuel lo half c0).2 +
                  (checkDiscTree bits p k loBd hiBd fuel (lo + half) (len - half)
                    (c0 + (checkDiscTree bits p k loBd hiBd fuel lo half c0).2)).2)).2
              = (checkDiscTree bits p k loBd hiBd fuel lo half c0).2 +
                (checkDiscTree bits p k loBd hiBd fuel (lo + half) (len - half)
                  (c0 + (checkDiscTree bits p k loBd hiBd fuel lo half c0).2)).2 := rfl
            _ = prefRange bits p lo half + prefRange bits p (lo + half) (len - half) := by
                rw [hcntL] at hcntR ⊢; rw [hcntR]
            _ = prefRange bits p lo (half + (len - half)) := (prefRange_add bits p lo half (len - half)).symm
            _ = prefRange bits p lo len := by rw [← hlen_eq]
        · by_cases hlt : j < lo + half
          · exact hbdL j h1 hlt
          · have hR := hbdR j (by omega) (by omega)
            have heq : c0 + prefRange bits p lo (j - lo) =
                (c0 + (checkDiscTree bits p k loBd hiBd fuel lo half c0).2) +
                prefRange bits p (lo + half) (j - (lo + half)) := by
              have hs : j - lo = half + (j - (lo + half)) := by omega
              rw [hs, prefRange_add, ← hcntL]; omega
            rwa [heq]

lemma checkDisc_sound {bits p k loBd hiBd : ℕ} (h : checkDisc bits p k loBd hiBd = true) :
    0 < p ∧ prefMod bits p p = k ∧
    ∀ X : ℕ,
      (k : ℤ) * (X : ℤ) ≤ (p : ℤ) * (prefMod bits p X : ℤ) + (loBd : ℤ) ∧
      (p : ℤ) * (prefMod bits p X : ℤ) ≤ (k : ℤ) * (X : ℤ) + (hiBd : ℤ) := by
  simp only [checkDisc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, _⟩, hok⟩, hk_raw⟩ := h
  obtain ⟨hcnt, hbd⟩ := checkDiscTree_sound bits p k loBd hiBd 15 0 p 0 hok
  have hk : prefMod bits p p = k := by
    have := prefMod_add_eq bits p 0 p
    simp [prefMod] at this
    omega
  refine ⟨hp, hk, fun X => ?_⟩
  have hdiv : X = (X / p) * p + (X % p) := by rw [Nat.mul_comm]; exact (Nat.div_add_mod X p).symm
  have hpm : prefMod bits p X = (X / p) * k + prefMod bits p (X % p) := by
    conv_lhs => rw [hdiv]
    rw [prefMod_add_mul_p, hk]
  have hmod := hbd (X % p) (Nat.zero_le _) (by simpa using Nat.mod_lt X hp)
  have hpr : prefRange bits p 0 (X % p) = prefMod bits p (X % p) := by
    have := prefMod_add_eq bits p 0 (X % p)
    simp [prefMod] at this
    exact this.symm
  rw [Nat.sub_zero, Nat.zero_add, hpr] at hmod
  have hdivZ : (X : ℤ) = (X / p : ℤ) * (p : ℤ) + ((X % p : ℕ) : ℤ) := by exact_mod_cast hdiv
  have hpmZ : (prefMod bits p X : ℤ) = (X / p : ℤ) * (k : ℤ) + (prefMod bits p (X % p) : ℤ) := by
    exact_mod_cast hpm
  have h1Z : (k : ℤ) * ((X % p : ℕ) : ℤ) ≤ (p : ℤ) * (prefMod bits p (X % p) : ℤ) + (loBd : ℤ) := by
    exact_mod_cast hmod.1
  have h2Z : (p : ℤ) * (prefMod bits p (X % p) : ℤ) ≤ (k : ℤ) * ((X % p : ℕ) : ℤ) + (hiBd : ℤ) := by
    exact_mod_cast hmod.2
  rw [hdivZ, hpmZ]
  constructor <;> nlinarith

lemma Row.card_eq_sub {r : Row} {N : ℕ} (hle : r.un * N / r.ud ≤ r.vn * N / r.vd) :
    (r.toFinset N).card = prefMod r.bits r.p (r.vn * N / r.vd) - prefMod r.bits r.p (r.un * N / r.ud) := by
  rw [Row.toFinset, prefMod_eq_card, prefMod_eq_card]
  have hsub : (Finset.Ioc 0 (r.un * N / r.ud)).filter (fun x => r.bits.testBit (x % r.p) = true) ⊆
              (Finset.Ioc 0 (r.vn * N / r.vd)).filter (fun x => r.bits.testBit (x % r.p) = true) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hle⟩, hx.2⟩
  have hsdiff : (Finset.Ioc 0 (r.vn * N / r.vd)).filter (fun x => r.bits.testBit (x % r.p) = true) \
                (Finset.Ioc 0 (r.un * N / r.ud)).filter (fun x => r.bits.testBit (x % r.p) = true) =
                (Finset.Ioc (r.un * N / r.ud) (r.vn * N / r.vd)).filter (fun x => r.bits.testBit (x % r.p) = true) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hb⟩, hnot⟩
      refine ⟨⟨?_, h2⟩, hb⟩
      by_contra hle'; push_neg at hle'
      exact hnot ⟨⟨h1, hle'⟩, hb⟩
    · rintro ⟨⟨h1, h2⟩, hb⟩
      exact ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) h1, h2⟩, hb⟩, fun ⟨⟨_, hle'⟩, _⟩ => (not_lt_of_ge hle' h1).elim⟩
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub]

lemma Row.card_ge_real {r : Row} {loBd hiBd : ℕ} (hdisc : checkDisc r.bits r.p r.k loBd hiBd = true)
    (hud : 0 < r.ud) (hvd : 0 < r.vd) (hord : r.un * r.vd ≤ r.vn * r.ud) (N : ℕ) :
    ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * ((r.k : ℝ) / r.p) * (N : ℝ) -
      ((loBd : ℝ) + (hiBd : ℝ) + (r.k : ℝ)) / (r.p : ℝ) ≤ ((r.toFinset N).card : ℝ) := by
  obtain ⟨hp, _, hbd⟩ := checkDisc_sound hdisc
  set lo := r.un * N / r.ud
  set hi := r.vn * N / r.vd
  have hle : lo ≤ hi := by
    have hq1 : lo * r.ud ≤ r.un * N := Nat.div_mul_le_self _ _
    have hq2 : r.vn * N < (hi + 1) * r.vd := by
      have hq := Nat.div_add_mod (r.vn * N) r.vd
      have hm := Nat.mod_lt (r.vn * N) hvd
      change r.vd * hi + r.vn * N % r.vd = r.vn * N at hq
      have : (hi + 1) * r.vd = r.vd * hi + r.vd := by ring
      omega
    have hmul : lo * (r.ud * r.vd) < (hi + 1) * (r.ud * r.vd) := by
      have h1 : lo * r.ud * r.vd ≤ r.un * N * r.vd := Nat.mul_le_mul_right _ hq1
      have h2 : r.un * N * r.vd ≤ r.vn * N * r.ud := by
        calc r.un * N * r.vd = N * (r.un * r.vd) := by ring
          _ ≤ N * (r.vn * r.ud) := Nat.mul_le_mul_left _ hord
          _ = r.vn * N * r.ud := by ring
      have h3 : r.vn * N * r.ud < (hi + 1) * r.vd * r.ud := Nat.mul_lt_mul_of_pos_right hq2 hud
      linarith
    have := Nat.lt_of_mul_lt_mul_right hmul
    omega
  rw [r.card_eq_sub hle]
  have hmono : prefMod r.bits r.p lo ≤ prefMod r.bits r.p hi := by
    rw [prefMod_eq_card, prefMod_eq_card]
    apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hle⟩, hx.2⟩
  rw [Nat.cast_sub hmono]
  have hhi_lo := (hbd hi).1
  have hlo_hi := (hbd lo).2
  have hpR : (0 : ℝ) < r.p := by exact_mod_cast hp
  have hudR : (0 : ℝ) < r.ud := by exact_mod_cast hud
  have hvdR : (0 : ℝ) < r.vd := by exact_mod_cast hvd
  have hhi_ge : (r.vn : ℝ) * N / r.vd - 1 ≤ (hi : ℝ) := by
    have hq := Nat.div_add_mod (r.vn * N) r.vd
    have hm := Nat.mod_lt (r.vn * N) hvd
    have hltN : r.vn * N < (hi + 1) * r.vd := by
      change r.vd * hi + r.vn * N % r.vd = r.vn * N at hq
      have : (hi + 1) * r.vd = r.vd * hi + r.vd := by ring
      omega
    have hltR : (r.vn : ℝ) * N < ((hi : ℝ) + 1) * r.vd := by exact_mod_cast hltN
    rw [sub_le_iff_le_add, div_le_iff₀ hvdR]; linarith
  have hlo_le : (lo : ℝ) ≤ (r.un : ℝ) * N / r.ud := by
    have hmulR : (lo : ℝ) * r.ud ≤ (r.un : ℝ) * N := by
      exact_mod_cast Nat.div_mul_le_self (r.un * N) r.ud
    exact (le_div_iff₀ hudR).mpr hmulR
  have hhi_bd : ((r.k : ℝ) * hi - (loBd : ℝ)) / r.p ≤ (prefMod r.bits r.p hi : ℝ) := by
    rw [div_le_iff₀ hpR]
    have hR : (r.k : ℝ) * hi ≤ (r.p : ℝ) * (prefMod r.bits r.p hi : ℝ) + (loBd : ℝ) := by
      exact_mod_cast hhi_lo
    linarith
  have hlo_bd : (prefMod r.bits r.p lo : ℝ) ≤ ((r.k : ℝ) * lo + (hiBd : ℝ)) / r.p := by
    rw [le_div_iff₀ hpR]
    have : (r.p : ℝ) * (prefMod r.bits r.p lo : ℝ) ≤ (r.k : ℝ) * lo + (hiBd : ℝ) := by
      exact_mod_cast hlo_hi
    linarith
  have hk_nn : (0 : ℝ) ≤ (r.k : ℝ) / r.p := by positivity
  have hdiff : ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N - 1 ≤ (hi : ℝ) - (lo : ℝ) := by
    have h1 : (r.vn : ℝ) / r.vd * N = (r.vn : ℝ) * N / r.vd := by ring
    have h2 : (r.un : ℝ) / r.ud * N = (r.un : ℝ) * N / r.ud := by ring
    linarith
  have hmul : (((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N - 1) * ((r.k : ℝ) / r.p) ≤
      ((hi : ℝ) - (lo : ℝ)) * ((r.k : ℝ) / r.p) :=
    mul_le_mul_of_nonneg_right hdiff hk_nn
  have hsub_bd : ((r.k : ℝ) * hi - (loBd : ℝ)) / r.p - ((r.k : ℝ) * lo + (hiBd : ℝ)) / r.p ≤
      (prefMod r.bits r.p hi : ℝ) - (prefMod r.bits r.p lo : ℝ) :=
    sub_le_sub hhi_bd hlo_bd
  have h1 : ((r.k : ℝ) * hi - (loBd : ℝ)) / r.p - ((r.k : ℝ) * lo + (hiBd : ℝ)) / r.p =
      ((hi : ℝ) - (lo : ℝ)) * ((r.k : ℝ) / r.p) - ((loBd : ℝ) + (hiBd : ℝ)) / r.p := by
    field_simp; ring
  have h2 : ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * ((r.k : ℝ) / r.p) * N -
      ((loBd : ℝ) + (hiBd : ℝ) + r.k) / r.p =
      (((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N - 1) * ((r.k : ℝ) / r.p) -
      ((loBd : ℝ) + (hiBd : ℝ)) / r.p := by
    field_simp; ring
  linarith

/-! ## 2. Row Validity, Exact Chaining, Disjointness & Strict Bounds -/

def unionRows (rows : List Row) (N : ℕ) : Finset ℕ :=
  (Finset.range rows.length).biUnion (fun i => (rows.getD i defaultRow).toFinset N)

lemma checkRowsValid_unpack {rows : List Row} {split jMax : ℕ}
    (hv : checkRowsValid rows split jMax = true) :
    0 < split ∧ split < rows.length ∧ 0 < jMax ∧
    (∀ i, i < rows.length →
      let r := rows.getD i defaultRow
      0 < r.ud ∧ 0 < r.vd ∧ 0 < r.p ∧ r.un * r.vd ≤ r.vn * r.ud ∧ r.vn ≤ r.vd) ∧
    (rows.getD 0 defaultRow).ud ≤ (rows.getD 0 defaultRow).un * (jMax + 1) ∧
    (rows.getD (rows.length - 1) defaultRow).vn = (rows.getD (rows.length - 1) defaultRow).vd ∧
    (∀ i, i + 1 < rows.length →
      (rows.getD i defaultRow).vn * (rows.getD (i + 1) defaultRow).ud =
      (rows.getD (i + 1) defaultRow).un * (rows.getD i defaultRow).vd) ∧
    (∀ i, i < split → 2 * (rows.getD i defaultRow).vn ≤ (rows.getD i defaultRow).vd) ∧
    (∀ i, split ≤ i → i < rows.length →
      (rows.getD i defaultRow).ud ≤ 2 * (rows.getD i defaultRow).un) := by
  unfold checkRowsValid at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hslt⟩, hjm⟩, hall⟩, h0, hlast⟩, hchain⟩, hlo⟩, hhi⟩ := hv
  refine ⟨hs, hslt, hjm, ?_, h0, hlast, ?_, hlo, ?_⟩
  · intro i hi
    have hr := hall _ (getD_mem_of_lt rows defaultRow hi)
    unfold rowValid at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩
  · intro i hi; exact hchain i (by omega)
  · intro i h1 h2
    have := hhi (i - split) (by omega)
    have heq : split + (i - split) = i := by omega
    rwa [heq] at this

lemma row_strict_bounds {r : Row} {N x : ℕ} (hud : 0 < r.ud) (_hvd : 0 < r.vd)
    (hx : x ∈ r.toFinset N) :
    r.un * N < x * r.ud ∧ x * r.vd ≤ r.vn * N := by
  obtain ⟨h1, h2, _⟩ := Row.mem_toFinset.mp hx
  constructor
  · have hq := Nat.div_add_mod (r.un * N) r.ud
    have hm := Nat.mod_lt (r.un * N) hud
    nlinarith
  · have := Nat.div_mul_le_self (r.vn * N) r.vd
    nlinarith

lemma chain_le {rows : List Row} {split jMax : ℕ} (hv : checkRowsValid rows split jMax = true) :
    ∀ i j, i < j → j < rows.length →
      (rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud ≤
      (rows.getD j defaultRow).un * (rows.getD i defaultRow).vd := by
  obtain ⟨_, _, _, hall, _, _, hchain, _, _⟩ := checkRowsValid_unpack hv
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact (hchain i hj).le
    · have h1 := ih (by omega) (by omega)
      have h2 := (hchain j hj).le
      have h3 := (hall j (by omega)).2.2.2.1
      have hjd : 0 < (rows.getD j defaultRow).ud := (hall j (by omega)).1
      have hjv : 0 < (rows.getD j defaultRow).vd := (hall j (by omega)).2.1
      have hstep : (rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd ≤
          (rows.getD j defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD i defaultRow).vd := by
        calc (rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd
            ≤ (rows.getD j defaultRow).un * (rows.getD i defaultRow).vd * (rows.getD j defaultRow).vd :=
              Nat.mul_le_mul_right _ h1
          _ = (rows.getD j defaultRow).un * (rows.getD j defaultRow).vd * (rows.getD i defaultRow).vd := by ring
          _ ≤ (rows.getD j defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD i defaultRow).vd :=
              Nat.mul_le_mul_right _ h3
      have hmid : (rows.getD i defaultRow).vn * (rows.getD (j + 1) defaultRow).ud *
          ((rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd) ≤
          (rows.getD (j + 1) defaultRow).un * (rows.getD i defaultRow).vd *
          ((rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd) := by
        calc (rows.getD i defaultRow).vn * (rows.getD (j + 1) defaultRow).ud *
              ((rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd)
            = ((rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd) *
              (rows.getD (j + 1) defaultRow).ud := by ring
          _ ≤ ((rows.getD j defaultRow).vn * (rows.getD j defaultRow).ud * (rows.getD i defaultRow).vd) *
              (rows.getD (j + 1) defaultRow).ud := Nat.mul_le_mul_right _ hstep
          _ = ((rows.getD j defaultRow).vn * (rows.getD (j + 1) defaultRow).ud) *
              ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud) := by ring
          _ ≤ ((rows.getD (j + 1) defaultRow).un * (rows.getD j defaultRow).vd) *
              ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud) := Nat.mul_le_mul_right _ h2
          _ = (rows.getD (j + 1) defaultRow).un * (rows.getD i defaultRow).vd *
              ((rows.getD j defaultRow).ud * (rows.getD j defaultRow).vd) := by ring
      exact Nat.le_of_mul_le_mul_right hmid (Nat.mul_pos hjd hjv)

lemma chain_u_le {rows : List Row} {split jMax : ℕ} (hv : checkRowsValid rows split jMax = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j < rows.length) :
    (rows.getD i defaultRow).un * (rows.getD j defaultRow).ud ≤
    (rows.getD j defaultRow).un * (rows.getD i defaultRow).ud := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
    have h1 := chain_le hv i j hlt hj
    have h2 := (hall i (by omega)).2.2.2.1
    have hvpos := (hall i (by omega)).2.1
    have hmul : (rows.getD i defaultRow).un * (rows.getD j defaultRow).ud * (rows.getD i defaultRow).vd ≤
        (rows.getD j defaultRow).un * (rows.getD i defaultRow).ud * (rows.getD i defaultRow).vd := by
      calc (rows.getD i defaultRow).un * (rows.getD j defaultRow).ud * (rows.getD i defaultRow).vd
          = ((rows.getD i defaultRow).un * (rows.getD i defaultRow).vd) * (rows.getD j defaultRow).ud := by ring
        _ ≤ ((rows.getD i defaultRow).vn * (rows.getD i defaultRow).ud) * (rows.getD j defaultRow).ud :=
            Nat.mul_le_mul_right _ h2
        _ = ((rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud) * (rows.getD i defaultRow).ud := by ring
        _ ≤ ((rows.getD j defaultRow).un * (rows.getD i defaultRow).vd) * (rows.getD i defaultRow).ud :=
            Nat.mul_le_mul_right _ h1
        _ = (rows.getD j defaultRow).un * (rows.getD i defaultRow).ud * (rows.getD i defaultRow).vd := by ring
    exact Nat.le_of_mul_le_mul_right hmul hvpos

lemma elem_lt_elem_of_row_lt {rows : List Row} {split jMax N i j x y : ℕ}
    (hv : checkRowsValid rows split jMax = true) (hij : i < j) (hj : j < rows.length)
    (hx : x ∈ (rows.getD i defaultRow).toFinset N) (hy : y ∈ (rows.getD j defaultRow).toFinset N) :
    x < y := by
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  have h1 := (row_strict_bounds (hall i (by omega)).1 (hall i (by omega)).2.1 hx).2
  have h2 := (row_strict_bounds (hall j hj).1 (hall j hj).2.1 hy).1
  have hc := chain_le hv i j hij hj
  have hvdi := (hall i (by omega)).2.1
  have hudj := (hall j hj).1
  have hmul : x * ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud) <
      y * ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud) := by
    calc x * ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud)
        = (x * (rows.getD i defaultRow).vd) * (rows.getD j defaultRow).ud := by ring
      _ ≤ ((rows.getD i defaultRow).vn * N) * (rows.getD j defaultRow).ud := Nat.mul_le_mul_right _ h1
      _ = ((rows.getD i defaultRow).vn * (rows.getD j defaultRow).ud) * N := by ring
      _ ≤ ((rows.getD j defaultRow).un * (rows.getD i defaultRow).vd) * N := Nat.mul_le_mul_right _ hc
      _ = ((rows.getD j defaultRow).un * N) * (rows.getD i defaultRow).vd := by ring
      _ < (y * (rows.getD j defaultRow).ud) * (rows.getD i defaultRow).vd := Nat.mul_lt_mul_of_pos_right h2 hvdi
      _ = y * ((rows.getD i defaultRow).vd * (rows.getD j defaultRow).ud) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma rows_pairwise_disjoint {rows : List Row} {split jMax : ℕ}
    (hv : checkRowsValid rows split jMax = true) (N : ℕ) :
    (Finset.range rows.length : Set ℕ).PairwiseDisjoint (fun i => (rows.getD i defaultRow).toFinset N) := by
  intro i hi j hj hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt_irrefl x (elem_lt_elem_of_row_lt hv h hj hxi hxj)
  · exact lt_irrefl x (elem_lt_elem_of_row_lt hv h hi hxj hxi)

lemma unionRows_card_eq_sum {rows : List Row} {split jMax : ℕ}
    (hv : checkRowsValid rows split jMax = true) (N : ℕ) :
    (unionRows rows N).card = ∑ i ∈ Finset.range rows.length, ((rows.getD i defaultRow).toFinset N).card :=
  Finset.card_biUnion (rows_pairwise_disjoint hv N)

lemma unionRows_subset_Icc {rows : List Row} {split jMax : ℕ}
    (hv : checkRowsValid rows split jMax = true) (N : ℕ) :
    unionRows rows N ⊆ Finset.Icc 1 N := by
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  intro x hx
  simp only [unionRows, Finset.mem_biUnion, Finset.mem_range] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨h1, h2, _⟩ := Row.mem_toFinset.mp hxi
  have hle : (rows.getD i defaultRow).vn * N / (rows.getD i defaultRow).vd ≤ N := by
    have hvd := (hall i hi).2.1
    have hvn := (hall i hi).2.2.2.2
    exact Nat.div_le_of_le_mul (by calc (rows.getD i defaultRow).vn * N
        ≤ (rows.getD i defaultRow).vd * N := Nat.mul_le_mul_right N hvn)
  exact Finset.mem_Icc.mpr ⟨by have := h1; exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), le_trans h2 hle⟩

lemma unique_row_of_mem {rows : List Row} {split jMax N x : ℕ}
    (hv : checkRowsValid rows split jMax = true) (hx : x ∈ unionRows rows N) :
    ∃! i, i < rows.length ∧ x ∈ (rows.getD i defaultRow).toFinset N := by
  simp only [unionRows, Finset.mem_biUnion, Finset.mem_range] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  refine ⟨i, ⟨hi, hxi⟩, fun j ⟨hj, hxj⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (rows_pairwise_disjoint hv N
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hne) hxj hxi

lemma card_le_jMax_of_sum_le {rows : List Row} {split jMax N : ℕ} {W : Finset ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hW : W ⊆ unionRows rows N) (hsum : ∑ w ∈ W, w ≤ N) :
    W.card ≤ jMax := by
  obtain ⟨_, hslt, _, hall, h0, _, _, _, _⟩ := checkRowsValid_unpack hv
  have h0ud := (hall 0 (by omega)).1
  have hlow : ∀ w ∈ W, (rows.getD 0 defaultRow).un * N < w * (rows.getD 0 defaultRow).ud := by
    intro w hw
    obtain ⟨i, ⟨hi, hwi⟩, _⟩ := unique_row_of_mem hv (hW hw)
    have hbw := (row_strict_bounds (hall i hi).1 (hall i hi).2.1 hwi).1
    have hu := chain_u_le hv (Nat.zero_le i) hi
    have hudi := (hall i hi).1
    have hmul : (rows.getD 0 defaultRow).un * N * (rows.getD i defaultRow).ud <
        w * (rows.getD 0 defaultRow).ud * (rows.getD i defaultRow).ud := by
      calc (rows.getD 0 defaultRow).un * N * (rows.getD i defaultRow).ud
          = ((rows.getD 0 defaultRow).un * (rows.getD i defaultRow).ud) * N := by ring
        _ ≤ ((rows.getD i defaultRow).un * (rows.getD 0 defaultRow).ud) * N := Nat.mul_le_mul_right _ hu
        _ = ((rows.getD i defaultRow).un * N) * (rows.getD 0 defaultRow).ud := by ring
        _ < (w * (rows.getD i defaultRow).ud) * (rows.getD 0 defaultRow).ud := Nat.mul_lt_mul_of_pos_right hbw h0ud
        _ = w * (rows.getD 0 defaultRow).ud * (rows.getD i defaultRow).ud := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  by_contra hgt
  push_neg at hgt
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_scaled : W.card * ((rows.getD 0 defaultRow).un * N) <
      (∑ w ∈ W, w) * (rows.getD 0 defaultRow).ud := by
    rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hne hlow
  have hcard_ge : (rows.getD 0 defaultRow).ud * N ≤ W.card * ((rows.getD 0 defaultRow).un * N) := by
    calc (rows.getD 0 defaultRow).ud * N
        ≤ ((rows.getD 0 defaultRow).un * (jMax + 1)) * N := Nat.mul_le_mul_right N h0
      _ = (jMax + 1) * ((rows.getD 0 defaultRow).un * N) := by ring
      _ ≤ W.card * ((rows.getD 0 defaultRow).un * N) := Nat.mul_le_mul_right _ hgt
  have hsum_le : (∑ w ∈ W, w) * (rows.getD 0 defaultRow).ud ≤ (rows.getD 0 defaultRow).ud * N := by
    calc (∑ w ∈ W, w) * (rows.getD 0 defaultRow).ud
        ≤ N * (rows.getD 0 defaultRow).ud := Nat.mul_le_mul_right _ hsum
      _ = (rows.getD 0 defaultRow).ud * N := mul_comm _ _
  omega

/-! ## 3. Bitmask & Pure-Row `(C1)` Soundness -/

lemma projModTree_testBit (g : ℕ) (_hg : 0 < g) :
    ∀ fuel m lo len r,
      1 ≤ fuel → lo ≤ r → r < lo + len → len ≤ 2 ^ (fuel - 1) →
      m.testBit (r - lo) = true →
      (projModTree g fuel m lo len).testBit (r % g) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; omega
  | succ fuel ih =>
    intro m lo len r _ h1 h2 hlen hm
    match len with
    | 0 => omega
    | 1 =>
      have hr : r = lo := by omega
      subst hr
      unfold projModTree
      simp only [Nat.sub_self, Nat.testBit_zero] at hm ⊢
      have hbit : m &&& 1 = 1 := by
        rw [Nat.and_one_is_mod]
        have := Nat.mod_lt m (by omega : 0 < 2)
        cases hmod : m % 2 with
        | zero => simp [hmod] at hm
        | succ t => omega
      simp [hbit, Nat.testBit_shiftLeft]
    | n + 2 =>
      let len := n + 2
      let half := len / 2
      have hfpos : 1 ≤ fuel := by
        cases fuel with
        | zero => simp at hlen
        | succ f => omega
      have hmne : m ≠ 0 := by intro h0; subst h0; simp at hm
      have hdef : projModTree g (fuel + 1) m lo len =
          (if m == 0 then 0
           else projModTree g fuel (m &&& ((1 <<< half) - 1)) lo half |||
                projModTree g fuel (m >>> half) (lo + half) (len - half)) := rfl
      rw [hdef]
      simp only [hmne, beq_iff_eq, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
      have hpw : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
        conv_lhs => rw [show fuel = (fuel - 1) + 1 by omega]
        ring
      have hlen' : len ≤ 2 ^ fuel := by simpa using hlen
      by_cases hlt : r < lo + half
      · left
        have hlo : (m &&& ((1 <<< half) - 1)).testBit (r - lo) = true := by
          rw [Nat.testBit_and, hm, Bool.true_and]
          rw [show (1 <<< half) - 1 = 2 ^ half - 1 by rw [Nat.shiftLeft_eq, one_mul]]
          rw [Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        exact ih (m &&& ((1 <<< half) - 1)) lo half r hfpos h1 hlt (by omega) hlo
      · right
        have hhi : (m >>> half).testBit (r - (lo + half)) = true := by
          rw [Nat.testBit_shiftRight]
          rwa [show half + (r - (lo + half)) = r - lo by omega]
        exact ih (m >>> half) (lo + half) (len - half) r hfpos (by omega) (by omega) (by omega) hhi

lemma projMod_testBit {bits m g r : ℕ} (hg : 0 < g) (hr : r < m) (hm : m ≤ 16384)
    (hb : bits.testBit r = true) :
    (projMod bits m g).testBit (r % g) = true := by
  unfold projMod
  simp only [show (g == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
  exact projModTree_testBit g hg 15 bits 0 m r (by omega) (Nat.zero_le _) (by omega) (by norm_num; omega) (by simpa using hb)

lemma maskToListTree_spec :
    ∀ fuel m lo len, 1 ≤ fuel → len ≤ 2 ^ (fuel - 1) →
      (maskToListTree fuel m lo len).Pairwise (· < ·) ∧
      ∀ x, x ∈ maskToListTree fuel m lo len ↔ lo ≤ x ∧ x < lo + len ∧ m.testBit (x - lo) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hf; omega
  | succ fuel ih =>
    intro m lo len _ hlen
    match len with
    | 0 =>
      exact ⟨by simp [maskToListTree], fun x => by simp [maskToListTree]; omega⟩
    | 1 =>
      unfold maskToListTree
      by_cases hb : (m &&& 1 == 1) = true
      · simp only [hb, ↓reduceIte, List.pairwise_singleton, true_and, List.mem_singleton]
        have hodd : m % 2 = 1 := by simp only [beq_iff_eq, Nat.and_one_is_mod] at hb; exact hb
        intro x; constructor
        · rintro rfl; exact ⟨le_rfl, by omega, by simp [Nat.testBit_zero, hodd]⟩
        · rintro ⟨h1, h2, _⟩; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.Pairwise.nil, true_and, List.not_mem_nil,
          false_iff, not_and]
        have heven : m % 2 = 0 := by
          simp only [beq_iff_eq, Nat.and_one_is_mod] at hb
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        intro x h1 h2 htb
        have : x = lo := by omega
        subst this
        simp [Nat.testBit_zero, heven] at htb
    | n + 2 =>
      let len := n + 2
      let half := len / 2
      have hfpos : 1 ≤ fuel := by
        cases fuel with
        | zero => simp at hlen
        | succ f => omega
      have hdef : maskToListTree (fuel + 1) m lo len =
          (if m == 0 then []
           else maskToListTree fuel (m &&& ((1 <<< half) - 1)) lo half ++
                maskToListTree fuel (m >>> half) (lo + half) (len - half)) := rfl
      rw [hdef]
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨by simp, fun x => by simp⟩
      · simp only [hm0, beq_iff_eq, ↓reduceIte]
        have hpw : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
          conv_lhs => rw [show fuel = (fuel - 1) + 1 by omega]
          ring
        have hlen' : len ≤ 2 ^ fuel := by simpa using hlen
        obtain ⟨hpL, hmL⟩ := ih (m &&& ((1 <<< half) - 1)) lo half hfpos (by omega)
        obtain ⟨hpR, hmR⟩ := ih (m >>> half) (lo + half) (len - half) hfpos (by omega)
        constructor
        · rw [List.pairwise_append]
          refine ⟨hpL, hpR, fun a ha b hb => ?_⟩
          have ha' := (hmL a).mp ha
          have hb' := (hmR b).mp hb
          omega
        · intro x
          rw [List.mem_append, hmL, hmR]
          have hmask : (1 <<< half) - 1 = 2 ^ half - 1 := by rw [Nat.shiftLeft_eq, one_mul]
          constructor
          · rintro (⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩)
            · refine ⟨h1, by omega, ?_⟩
              rw [Nat.testBit_and, Bool.and_eq_true] at ht; exact ht.1
            · refine ⟨by omega, by omega, ?_⟩
              rw [Nat.testBit_shiftRight] at ht
              rwa [show half + (x - (lo + half)) = x - lo by omega] at ht
          · rintro ⟨h1, h2, ht⟩
            by_cases hlt : x < lo + half
            · left; refine ⟨h1, hlt, ?_⟩
              rw [Nat.testBit_and, ht, Bool.true_and, hmask, Nat.testBit_two_pow_sub_one]
              exact decide_eq_true (by omega)
            · right; refine ⟨by omega, by omega, ?_⟩
              rw [Nat.testBit_shiftRight]
              rwa [show half + (x - (lo + half)) = x - lo by omega]

lemma foldl_or_testBit {α : Type*} (l : List α) (f : α → ℕ) (acc b : ℕ) :
    (l.foldl (fun a x => a ||| (1 <<< f x)) acc).testBit b = true ↔
    acc.testBit b = true ∨ ∃ x ∈ l, f x = b := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      List.mem_cons]
    constructor
    · rintro ((ha | hsh) | ⟨x, hx, hfx⟩)
      · exact Or.inl ha
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
        have heq : f hd = b := by
          have hb0 : (1 : ℕ).testBit (b - f hd) = true := hsh.2
          have hsub0 : b - f hd = 0 := by
            by_contra hne
            have h1le : 1 ≤ b - f hd := by omega
            have hpow : 2 ≤ 2 ^ (b - f hd) := by
              calc 2 = 2 ^ 1 := by ring
                _ ≤ 2 ^ (b - f hd) := Nat.pow_le_pow_right (by omega) h1le
            have htf : (1 : ℕ).testBit (b - f hd) = false := Nat.testBit_lt_two_pow (by omega)
            rw [hb0] at htf; cases htf
          omega
        exact Or.inr ⟨hd, Or.inl rfl, heq⟩
      · exact Or.inr ⟨x, Or.inr hx, hfx⟩
    · rintro (ha | ⟨x, rfl | hx, hfx⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr (by simp [hfx]))
      · exact Or.inr ⟨x, hx, hfx⟩

lemma foldOrTree_testBit (f : ℕ → ℕ) :
    ∀ fuel lo len b, 1 ≤ fuel → len ≤ 2 ^ (fuel - 1) →
      ((foldOrTree f fuel lo len).testBit b = true ↔
        ∃ s, lo ≤ s ∧ s < lo + len ∧ (f s).testBit b = true) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro lo len b _ hlen
    rcases len with _ | len'
    · simp [foldOrTree]; intro x h1 h2; omega
    · rcases len' with _ | len''
      · simp [foldOrTree]
        constructor
        · intro h; exact ⟨lo, le_refl _, le_refl _, h⟩
        · rintro ⟨s, h1, h2, h3⟩
          have : s = lo := by omega
          rwa [← this]
      · set len := len'' + 2
        set half := len / 2
        have hhalf_pos : 1 ≤ half := by omega
        have hhalf_lt : half < len := by omega
        have hrem_pos : 1 ≤ len - half := by omega
        have hfpos : 1 ≤ fuel := by
          cases fuel with
          | zero => simp at hlen; omega
          | succ _ => omega
        have hpw : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
          conv_lhs => rw [show fuel = (fuel - 1) + 1 by omega]
          rw [pow_succ]; ring
        have hlen' : len ≤ 2 ^ fuel := by simpa using hlen
        have hL_le : half ≤ 2 ^ (fuel - 1) := by omega
        have hR_le : len - half ≤ 2 ^ (fuel - 1) := by omega
        have hdef : foldOrTree f (fuel + 1) lo len =
            foldOrTree f fuel lo half ||| foldOrTree f fuel (lo + half) (len - half) := rfl
        rw [hdef, Nat.testBit_or, Bool.or_eq_true,
            ih lo half b hfpos hL_le, ih (lo + half) (len - half) b hfpos hR_le]
        constructor
        · rintro (⟨s, h1, h2, h3⟩ | ⟨s, h1, h2, h3⟩)
          · exact ⟨s, h1, by omega, h3⟩
          · exact ⟨s, by omega, by omega, h3⟩
        · rintro ⟨s, h1, h2, h3⟩
          by_cases hs : s < lo + half
          · left; exact ⟨s, h1, hs, h3⟩
          · right; exact ⟨s, by omega, by omega, h3⟩

def NatTree.toList : NatTree → List ℕ
  | .empty => []
  | .leaf x => [x]
  | .node _ l r => l.toList ++ r.toList

def NatTree.WF : NatTree → Prop
  | .empty => True
  | .leaf _ => True
  | .node sz l r => sz = l.size + r.size ∧ l.WF ∧ r.WF

lemma NatTree.size_eq_length : ∀ {t : NatTree}, t.WF → t.size = t.toList.length
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node _ l r, ⟨hsz, hwl, hwr⟩ => by
    rw [NatTree.size, NatTree.toList, List.length_append, hsz,
        NatTree.size_eq_length hwl, NatTree.size_eq_length hwr]

lemma NatTree.getD_eq_toList : ∀ {t : NatTree}, t.WF → ∀ i d, t.getD i d = t.toList.getD i d
  | .empty, _, _, _ => by simp [NatTree.getD, NatTree.toList]
  | .leaf x, _, i, d => by
    cases i <;> simp [NatTree.getD, NatTree.toList]
  | .node _ l r, ⟨_, hwl, hwr⟩, i, d => by
    simp only [NatTree.getD, NatTree.toList, NatTree.size_eq_length hwl]
    by_cases h : i < l.toList.length
    · rw [if_pos h, NatTree.getD_eq_toList hwl i d]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [if_neg h, NatTree.getD_eq_toList hwr (i - l.toList.length) d]
      have hge : l.toList.length ≤ i := Nat.le_of_not_lt h
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

lemma maskToTree_spec :
    ∀ fuel m lo len,
      (maskToTree fuel m lo len).WF ∧
      (maskToTree fuel m lo len).toList = maskToListTree fuel m lo len := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨trivial, rfl⟩
  | succ fuel ih =>
    intro m lo len
    rcases len with _ | len'
    · exact ⟨trivial, rfl⟩
    · rcases len' with _ | len''
      · simp only [maskToTree, maskToListTree]
        by_cases h : (m &&& 1 == 1) = true
        · rw [if_pos h, if_pos h]; exact ⟨trivial, rfl⟩
        · rw [if_neg h, if_neg h]; exact ⟨trivial, rfl⟩
      · set len := len'' + 2
        set half := len / 2
        set maskLo := (1 <<< half) - 1
        by_cases hm : (m == 0) = true
        · have h1 : maskToTree (fuel + 1) m lo len = .empty := by
            show (if m == 0 then NatTree.empty else _) = .empty; rw [if_pos hm]
          have h2 : maskToListTree (fuel + 1) m lo len = [] := by
            show (if m == 0 then [] else _) = []; rw [if_pos hm]
          rw [h1, h2]; exact ⟨trivial, rfl⟩
        · have ⟨hwl, hl⟩ := ih (m &&& maskLo) lo half
          have ⟨hwr, hr⟩ := ih (m >>> half) (lo + half) (len - half)
          have h1 : maskToTree (fuel + 1) m lo len =
              (match maskToTree fuel (m &&& maskLo) lo half,
                     maskToTree fuel (m >>> half) (lo + half) (len - half) with
               | .empty, r => r
               | l, .empty => l
               | l, r => .node (l.size + r.size) l r) := by
            show (if m == 0 then NatTree.empty else _) = _
            rw [if_neg hm]; rfl
          have h2 : maskToListTree (fuel + 1) m lo len =
              maskToListTree fuel (m &&& maskLo) lo half ++
              maskToListTree fuel (m >>> half) (lo + half) (len - half) := by
            show (if m == 0 then [] else _) = _; rw [if_neg hm]
          rw [h1, h2, ← hl, ← hr]
          cases hL : maskToTree fuel (m &&& maskLo) lo half <;>
          cases hR : maskToTree fuel (m >>> half) (lo + half) (len - half) <;>
          simp only [hL, hR] at hwl hwr ⊢
          · exact ⟨trivial, rfl⟩
          · exact ⟨trivial, by simp [NatTree.toList]⟩
          · exact ⟨hwr, by simp [NatTree.toList]⟩
          · exact ⟨trivial, by simp [NatTree.toList]⟩
          · exact ⟨⟨rfl, trivial, trivial⟩, by simp [NatTree.toList]⟩
          · exact ⟨⟨rfl, trivial, hwr⟩, by simp [NatTree.toList]⟩
          · exact ⟨hwl, by simp [NatTree.toList]⟩
          · exact ⟨⟨rfl, hwl, trivial⟩, by simp [NatTree.toList]⟩
          · exact ⟨⟨rfl, hwl, hwr⟩, by simp [NatTree.toList]⟩

lemma windowSumsMask_of_pure {bits p j : ℕ} {W : Finset ℕ} {lo hi : ℕ}
    (hp : 0 < p) (hp_le : p ≤ 16384) (hj : 0 < j)
    (hW_sub : W ⊆ (Finset.Ioc lo hi).filter (fun x => bits.testBit (x % p) = true))
    (hW_pure : ∀ z ∈ (Finset.Ioc lo hi).filter (fun x => bits.testBit (x % p) = true),
      ∀ a ∈ W, ∀ b ∈ W, a ≤ z → z ≤ b → z ∈ W)
    (hW_card : W.card = j) :
    (windowSumsMask bits p j).testBit ((∑ w ∈ W, w) % (j * p)) = true := by
  set els := maskToListTree 15 bits 0 p
  have ⟨hels_pw, hels_mem⟩ := maskToListTree_spec 15 bits 0 p (by omega) (by norm_num; omega)
  have hels_iff : ∀ r, r ∈ els ↔ r < p ∧ bits.testBit r = true := by
    intro r; simpa using hels_mem r
  set k := els.length
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  set w0 := W.min' hW_ne
  have hw0_mem : w0 ∈ W := Finset.min'_mem W hW_ne
  have hw0_f := Finset.mem_filter.mp (hW_sub hw0_mem)
  have hr0_mem : w0 % p ∈ els := (hels_iff _).mpr ⟨Nat.mod_lt _ hp, hw0_f.2⟩
  have hk_pos : 0 < k := List.length_pos_of_mem hr0_mem
  obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hr0_mem
  let q0 := w0 / p
  let seq (t : ℕ) : ℕ := (q0 + (s + t) / k) * p + els[(s + t) % k]'(Nat.mod_lt _ hk_pos)
  have hseq_mod_lt : ∀ t, els[(s + t) % k]'(Nat.mod_lt _ hk_pos) < p :=
    fun t => ((hels_iff _).mp (List.getElem_mem _)).1
  have hseq_strict : StrictMono seq := by
    intro a b hab
    have hst : s + a < s + b := by omega
    have hdiv_le : (s + a) / k ≤ (s + b) / k := Nat.div_le_div_right hst.le
    rcases Nat.eq_or_lt_of_le hdiv_le with heq | hlt
    · have hmod_lt : (s + a) % k < (s + b) % k := by
        have h1 := Nat.div_add_mod (s + a) k
        have h2 := Nat.div_add_mod (s + b) k
        rw [heq] at h1; omega
      have hel_lt : els[(s + a) % k]'(Nat.mod_lt _ hk_pos) < els[(s + b) % k]'(Nat.mod_lt _ hk_pos) :=
        List.pairwise_iff_getElem.mp hels_pw _ _ _ _ hmod_lt
      simp only [seq, heq]; omega
    · have h1 := hseq_mod_lt a
      have hq : q0 + (s + a) / k + 1 ≤ q0 + (s + b) / k := by omega
      have hmul : (q0 + (s + a) / k) * p + p ≤ (q0 + (s + b) / k) * p := by
        calc (q0 + (s + a) / k) * p + p = (q0 + (s + a) / k + 1) * p := by ring
          _ ≤ (q0 + (s + b) / k) * p := Nat.mul_le_mul_right p hq
      simp only [seq]; omega
  have hseq_0 : seq 0 = w0 := by
    change (w0 / p + (s + 0) / k) * p + els[(s + 0) % k]'(Nat.mod_lt _ hk_pos) = w0
    have hdk : (s + 0) / k = 0 := Nat.div_eq_of_lt hs_lt
    have hmk : s % k = s := Nat.mod_eq_of_lt hs_lt
    rw [hdk, Nat.add_zero]
    have hel : els[(s + 0) % k]'(Nat.mod_lt _ hk_pos) = w0 % p := by
      simpa [Nat.add_zero, hmk] using hs_eq
    rw [hel]
    calc (w0 / p) * p + w0 % p = p * (w0 / p) + w0 % p := by ring
      _ = w0 := Nat.div_add_mod w0 p
  have hseq_bit : ∀ t, bits.testBit (seq t % p) = true := by
    intro t
    have hm : seq t % p = els[(s + t) % k]'(Nat.mod_lt _ hk_pos) := by
      simp only [seq]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hseq_mod_lt t)]
    rw [hm]; exact ((hels_iff _).mp (List.getElem_mem _)).2
  have hseq_cover : ∀ y, w0 ≤ y → bits.testBit (y % p) = true → ∃ t, seq t = y := by
    intro y hy hby
    have hrmem : y % p ∈ els := (hels_iff _).mpr ⟨Nat.mod_lt _ hp, hby⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hrmem
    have hq_le : q0 ≤ y / p := Nat.div_le_div_right hy
    have hlt_y : q0 = y / p ∨ q0 < y / p := eq_or_lt_of_le hq_le
    have hpos : s ≤ (y / p - q0) * k + idx := by
      rcases hlt_y with hqe | hqlt
      · have hmod_le : w0 % p ≤ y % p := by
          have h1 : p * (w0 / p) + w0 % p = w0 := Nat.div_add_mod w0 p
          have h2 : p * (y / p) + y % p = y := Nat.div_add_mod y p
          change p * q0 + w0 % p = w0 at h1
          rw [← hqe] at h2
          omega
        by_contra hlt; push_neg at hlt
        simp only [← hqe, Nat.sub_self, zero_mul, zero_add] at hlt
        have hel_lt : els[idx]'hidx_lt < els[s]'hs_lt :=
          List.pairwise_iff_getElem.mp hels_pw idx s hidx_lt hs_lt hlt
        rw [hidx_eq, hs_eq] at hel_lt
        omega
      · have : 1 ≤ y / p - q0 := by omega
        have : k ≤ (y / p - q0) * k := Nat.le_mul_of_pos_left k this
        omega
    refine ⟨(y / p - q0) * k + idx - s, ?_⟩
    have hsum : s + ((y / p - q0) * k + idx - s) = idx + (y / p - q0) * k := by omega
    have hdv : (s + ((y / p - q0) * k + idx - s)) / k = y / p - q0 := by
      rw [hsum, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hidx_lt, Nat.zero_add]
    have hmd : (s + ((y / p - q0) * k + idx - s)) % k = idx := by
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
    simp only [seq, hdv, hmd, hidx_eq]
    rw [show q0 + (y / p - q0) = y / p by omega, Nat.mul_comm]
    exact Nat.div_add_mod y p
  have hW_eq : W = (Finset.range j).image seq := by
    have hsub_img : W ⊆ (Finset.range j).image seq := by
      have hcard_le : ∀ n w, w ∈ W → seq n = w → n < j := by
        intro n w hw hsw
        have hsub_n : (Finset.range (n + 1)).image seq ⊆ W := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hge_w0 : w0 ≤ seq t := by rw [← hseq_0]; exact hseq_strict.monotone (Nat.zero_le t)
          have hle_w : seq t ≤ w := by rw [← hsw]; exact hseq_strict.monotone ht_le
          have hw_f := Finset.mem_filter.mp (hW_sub hw)
          have hw0_I := Finset.mem_Ioc.mp hw0_f.1
          have hw_I := Finset.mem_Ioc.mp hw_f.1
          have hz_in : seq t ∈ (Finset.Ioc lo hi).filter (fun x => bits.testBit (x % p) = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hw0_I.1 hge_w0, le_trans hle_w hw_I.2⟩, hseq_bit t⟩
          exact hW_pure _ hz_in w0 hw0_mem w hw hge_w0 hle_w
        have hc := Finset.card_le_card hsub_n
        rw [Finset.card_image_of_injective _ hseq_strict.injective, Finset.card_range, hW_card] at hc
        omega
      intro w hw
      have hge : w0 ≤ w := Finset.min'_le W w hw
      have hbw := (Finset.mem_filter.mp (hW_sub hw)).2
      obtain ⟨t, htw⟩ := hseq_cover w hge hbw
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (hcard_le t w hw htw), htw⟩
    have hc : ((Finset.range j).image seq).card = W.card := by
      rw [Finset.card_image_of_injective _ hseq_strict.injective, Finset.card_range, hW_card]
    exact Finset.eq_of_subset_of_card_le hsub_img hc.le
  have hsum_eq : ∑ w ∈ W, w = ∑ t ∈ Finset.range j, seq t := by
    rw [hW_eq, Finset.sum_image (fun a _ b _ h => hseq_strict.injective h)]
  have hfold_eq : (List.range j).foldl (fun sum t =>
      let idx := s + t
      let q := idx / k
      let r := idx - q * k
      sum + els.toArray.getD r 0 + p * q) 0 =
      ∑ t ∈ Finset.range j, (els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k)) := by
    have hgen : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun sum t =>
        let idx := s + t
        let q := idx / k
        let r := idx - q * k
        sum + els.toArray.getD r 0 + p * q) acc =
        acc + (l.map (fun t => els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k))).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        have hr_eq : s + hd - (s + hd) / k * k = (s + hd) % k := by
          have hdm : k * ((s + hd) / k) + (s + hd) % k = s + hd := Nat.div_add_mod (s + hd) k
          have hm : (s + hd) / k * k = k * ((s + hd) / k) := mul_comm _ _
          omega
        have hget : els.toArray.getD ((s + hd) % k) 0 = els[(s + hd) % k]'(Nat.mod_lt _ hk_pos) := by
          simp only [Array.getD, List.size_toArray]
          exact dif_pos (Nat.mod_lt _ hk_pos)
        rw [hr_eq, hget]; omega
    rw [hgen, Nat.zero_add]
    have hsum_range : ∀ n : ℕ, ((List.range n).map (fun t => els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k))).sum =
        ∑ t ∈ Finset.range n, (els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k)) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, ihn, Finset.sum_range_succ]; simp
    exact hsum_range j
  have hsum_shift : ∑ t ∈ Finset.range j, (els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k)) +
      q0 * (j * p) = ∑ t ∈ Finset.range j, seq t := by
    have hqsum : ∑ _t ∈ Finset.range j, q0 * p = q0 * (j * p) := by
      simp [Finset.sum_const, Finset.card_range]; ring
    rw [← hqsum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; simp only [seq]; ring
  have hmod_eq : (∑ t ∈ Finset.range j, (els[(s + t) % k]'(Nat.mod_lt _ hk_pos) + p * ((s + t) / k))) % (j * p) =
      (∑ w ∈ W, w) % (j * p) := by
    rw [hsum_eq, ← hsum_shift, Nat.add_mul_mod_self_right]
  have hk_le : k ≤ p := by
    have hnd : els.Nodup := hels_pw.imp (fun {a b} h => Nat.ne_of_lt h)
    have hsub : els.toFinset ⊆ Finset.range p := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr ((hels_iff x).mp hx).1
    have hcard : els.toFinset.card ≤ (Finset.range p).card := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
    exact hcard
  set tr := maskToTree 15 bits 0 p
  have ⟨htr_wf, htr_list⟩ := maskToTree_spec 15 bits 0 p
  have htr_size : tr.size = k := by
    rw [NatTree.size_eq_length htr_wf, htr_list]
  have htr_getD : ∀ r (hr : r < k), tr.getD r 0 = els[r]'hr := by
    intro r hr
    rw [NatTree.getD_eq_toList htr_wf, htr_list, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hr]
    rfl
  have hget_eq : foldOrTree (fun s =>
      let tot := (List.range j).foldl (fun sum t =>
        let idx := s + t
        let q := idx / k
        let r := idx - q * k
        sum + els.toArray.getD r 0 + p * q) 0
      1 <<< (tot % (j * p))) 15 0 k = windowSumsMask bits p j := by
    unfold windowSumsMask
    change _ = if tr.size == 0 then 0 else _
    rw [htr_size, if_neg (by simp; omega)]
    congr 1
    funext s
    have hinner : (List.range j).foldl (fun sum t =>
        let idx := s + t
        let q := idx / k
        let r := idx - q * k
        sum + els.toArray.getD r 0 + p * q) 0 =
        (List.range j).foldl (fun sum t =>
        let idx := s + t
        let q := idx / k
        let r := idx - q * k
        sum + tr.getD r 0 + p * q) 0 := by
      have hg : ∀ (l : List ℕ) (acc : ℕ),
          l.foldl (fun sum t =>
            let idx := s + t; let q := idx / k; let r := idx - q * k
            sum + els.toArray.getD r 0 + p * q) acc =
          l.foldl (fun sum t =>
            let idx := s + t; let q := idx / k; let r := idx - q * k
            sum + tr.getD r 0 + p * q) acc := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons hd tl ih =>
          intro acc
          simp only [List.foldl_cons]
          have hr_eq : s + hd - (s + hd) / k * k = (s + hd) % k := by
            have hdm : k * ((s + hd) / k) + (s + hd) % k = s + hd := Nat.div_add_mod (s + hd) k
            have hm : (s + hd) / k * k = k * ((s + hd) / k) := mul_comm _ _
            omega
          have hlt : (s + hd) % k < k := Nat.mod_lt _ hk_pos
          have ha : els.toArray.getD ((s + hd) % k) 0 = els[(s + hd) % k]'hlt := by
            simp only [Array.getD, List.size_toArray]; exact dif_pos hlt
          have hb : tr.getD ((s + hd) % k) 0 = els[(s + hd) % k]'hlt := htr_getD _ hlt
          rw [hr_eq, ha, hb]
          exact ih _
      exact hg (List.range j) 0
    rw [hinner]
  rw [← hget_eq]
  rw [foldOrTree_testBit _ 15 0 k _ (by omega) (by norm_num; omega)]
  refine ⟨s, Nat.zero_le _, by omega, ?_⟩
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  rw [hfold_eq, hmod_eq, decide_eq_true_eq]

/-- Extract the bitwise-disjointness fact from `checkPureRows = true` without unfolding `projMod`. -/
lemma checkPureRows_get {rows : List Row} {split jMax i j k : ℕ}
    (hpure : checkPureRows rows split jMax = true)
    (hi : i < split) (hj2 : 2 ≤ j) (hjM : j ≤ jMax) (hk : k < rows.length)
    (hov1 : j * (rows.getD i defaultRow).un * (rows.getD k defaultRow).vd <
            (rows.getD k defaultRow).vn * (rows.getD i defaultRow).ud)
    (hov2 : (rows.getD k defaultRow).un * (rows.getD i defaultRow).vd <
            j * (rows.getD i defaultRow).vn * (rows.getD k defaultRow).ud) :
    let ri := rows.getD i defaultRow
    let rk := rows.getD k defaultRow
    let g := Nat.gcd (j * ri.p) rk.p
    (projMod (windowSumsMask ri.bits ri.p j) (j * ri.p) g &&& projMod rk.bits rk.p g) = 0 := by
  unfold checkPureRows at hpure
  simp only [List.all_eq_true, List.mem_range] at hpure
  have hchk := hpure i hi (j - 2) (by omega) k hk
  rw [show j - 2 + 2 = j by omega] at hchk
  have hcond : (decide (j * (rows.getD i defaultRow).un * (rows.getD k defaultRow).vd <
      (rows.getD k defaultRow).vn * (rows.getD i defaultRow).ud) &&
    decide ((rows.getD k defaultRow).un * (rows.getD i defaultRow).vd <
      j * (rows.getD i defaultRow).vn * (rows.getD k defaultRow).ud)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hov1, hov2⟩
  rw [hcond, if_pos rfl, beq_iff_eq] at hchk
  exact hchk

/-- **Exact pure-row `(C1)` soundness:** no pure consecutive block `W` of length `2 ≤ |W| ≤ jMax`
inside a single emitter row `i < split` can sum to ANY element of `unionRows rows N`. -/
theorem checkPureRows_sound {rows : List Row} {split jMax N i z : ℕ} {W : Finset ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hi : i < split) (hW_sub : W ⊆ (rows.getD i defaultRow).toFinset N)
    (hW_pure : ∀ x ∈ (rows.getD i defaultRow).toFinset N,
      ∀ a ∈ W, ∀ b ∈ W, a ≤ x → x ≤ b → x ∈ W)
    (hcard2 : 2 ≤ W.card) (hcardM : W.card ≤ jMax)
    (hsum : ∑ w ∈ W, w = z) :
    z ∉ unionRows rows N := by
  intro hz
  obtain ⟨_, hslt, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  obtain ⟨k, ⟨hk, hzk⟩, _⟩ := unique_row_of_mem hv hz
  set ri := rows.getD i defaultRow
  set rk := rows.getD k defaultRow
  have hpi_le : ri.p ≤ 16384 := hplen ri (getD_mem_of_lt rows defaultRow (by omega))
  have hpk_le : rk.p ≤ 16384 := hplen rk (getD_mem_of_lt rows defaultRow hk)
  have hpi_pos : 0 < ri.p := (hall i (by omega)).2.2.1
  have hpk_pos : 0 < rk.p := (hall k hk).2.2.1
  have hudi : 0 < ri.ud := (hall i (by omega)).1
  have hvdi : 0 < ri.vd := (hall i (by omega)).2.1
  have hudk : 0 < rk.ud := (hall k hk).1
  have hvdk : 0 < rk.vd := (hall k hk).2.1
  set j := W.card
  have hz_lo : j * ri.un * N < z * ri.ud := by
    have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hsum, Finset.sum_mul]
    have hlt : j * (ri.un * N) < ∑ w ∈ W, w * ri.ud := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hne (fun w hw => (row_strict_bounds hudi hvdi (hW_sub hw)).1)
    linarith [mul_assoc j ri.un N]
  have hz_hi : z * ri.vd ≤ j * ri.vn * N := by
    rw [← hsum, Finset.sum_mul]
    have hle : ∑ w ∈ W, w * ri.vd ≤ j * (ri.vn * N) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun w hw => (row_strict_bounds hudi hvdi (hW_sub hw)).2)
    linarith [mul_assoc j ri.vn N]
  have hzk_b := row_strict_bounds hudk hvdk hzk
  have hNpos : 0 < N := by
    have := Finset.mem_Icc.mp (unionRows_subset_Icc hv N hz); omega
  have hov1 : j * ri.un * rk.vd < rk.vn * ri.ud := by
    have hmul : j * ri.un * rk.vd * N < rk.vn * ri.ud * N := by
      calc j * ri.un * rk.vd * N = (j * ri.un * N) * rk.vd := by ring
        _ < (z * ri.ud) * rk.vd := Nat.mul_lt_mul_of_pos_right hz_lo hvdk
        _ = (z * rk.vd) * ri.ud := by ring
        _ ≤ (rk.vn * N) * ri.ud := Nat.mul_le_mul_right _ hzk_b.2
        _ = rk.vn * ri.ud * N := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hov2 : rk.un * ri.vd < j * ri.vn * rk.ud := by
    have hmul : rk.un * ri.vd * N < j * ri.vn * rk.ud * N := by
      calc rk.un * ri.vd * N = (rk.un * N) * ri.vd := by ring
        _ < (z * rk.ud) * ri.vd := Nat.mul_lt_mul_of_pos_right hzk_b.1 hvdi
        _ = (z * ri.vd) * rk.ud := by ring
        _ ≤ (j * ri.vn * N) * rk.ud := Nat.mul_le_mul_right _ hz_hi
        _ = j * ri.vn * rk.ud * N := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hchk := checkPureRows_get hpure hi hcard2 hcardM hk hov1 hov2
  set g := Nat.gcd (j * ri.p) rk.p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hpk_pos
  have hbit_i : (windowSumsMask ri.bits ri.p j).testBit (z % (j * ri.p)) = true := by
    rw [← hsum]
    exact windowSumsMask_of_pure hpi_pos (by omega) (by omega) hW_sub hW_pure rfl
  have hjp_le : j * ri.p ≤ 16384 := le_trans (Nat.mul_le_mul_right _ hcardM) (hjp i hi)
  have hpi : (projMod (windowSumsMask ri.bits ri.p j) (j * ri.p) g).testBit (z % g) = true := by
    rw [← Nat.mod_mod_of_dvd z (Nat.gcd_dvd_left (j * ri.p) rk.p)]
    have hlt : z % (j * ri.p) < j * ri.p := Nat.mod_lt z (Nat.mul_pos (by omega : 0 < j) hpi_pos)
    exact @projMod_testBit (windowSumsMask ri.bits ri.p j) (j * ri.p) g (z % (j * ri.p)) hg_pos hlt hjp_le hbit_i
  have hpk : (projMod rk.bits rk.p g).testBit (z % g) = true := by
    rw [← Nat.mod_mod_of_dvd z (Nat.gcd_dvd_right (j * ri.p) rk.p)]
    have hlt : z % rk.p < rk.p := Nat.mod_lt z hpk_pos
    exact @projMod_testBit rk.bits rk.p g (z % rk.p) hg_pos hlt (by omega) (Row.mem_toFinset.mp hzk).2.2
  have h0bit : (projMod (windowSumsMask ri.bits ri.p j) (j * ri.p) g &&&
      projMod rk.bits rk.p g).testBit (z % g) = false := by
    rw [hchk, Nat.zero_testBit]
  rw [Nat.testBit_and, hpi, hpk] at h0bit
  cases h0bit

/-! ## 4. Greedy CSF Extraction -/

def isConsecSumDesc : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | h :: t, target, acc, len =>
    let s := acc + h
    let l := len + 1
    if s > target then false
    else if s == target && l ≥ 2 then true
    else isConsecSumDesc t target s l

def hasConsecSumDesc : List ℕ → ℕ → Bool
  | [], _ => false
  | h :: t, target => isConsecSumDesc (h :: t) target 0 0 || hasConsecSumDesc t target

def greedyAux : List ℕ → List ℕ → List ℕ
  | [], kept => kept
  | x :: xs, kept =>
    if hasConsecSumDesc kept x then greedyAux xs kept else greedyAux xs (x :: kept)

def greedySet (T : Finset ℕ) : Finset ℕ :=
  (greedyAux (T.sort (· ≤ ·)) []).toFinset

lemma isConsecSumDesc_sound :
    ∀ (kept : List ℕ) (target acc len : ℕ),
      isConsecSumDesc kept target acc len = true →
      ∃ pre : List ℕ, pre ≠ [] ∧ pre <+: kept ∧ len + pre.length ≥ 2 ∧ acc + pre.sum = target := by
  intro kept
  induction kept with
  | nil => intro _ _ _ h; simp [isConsecSumDesc] at h
  | cons h t ih =>
    intro target acc len hc
    unfold isConsecSumDesc at hc
    dsimp only at hc
    by_cases hgt : acc + h > target
    · simp [hgt] at hc
    · by_cases heq : (acc + h == target && decide (len + 1 ≥ 2)) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at heq
        exact ⟨[h], by simp, ⟨t, by simp⟩, by simp; omega, by simp; omega⟩
      · have hc' : isConsecSumDesc t target (acc + h) (len + 1) = true := by
          simp only [hgt, ↓reduceIte, heq, Bool.false_eq_true] at hc
          exact hc
        obtain ⟨pre, _, hpre, hlen, hsum⟩ := ih target (acc + h) (len + 1) hc'
        obtain ⟨u, hu⟩ := hpre
        exact ⟨h :: pre, by simp, ⟨u, by simp [hu]⟩, by simp; omega, by simp; omega⟩

lemma isConsecSumDesc_complete :
    ∀ (kept : List ℕ) (target acc len : ℕ),
      (∀ y ∈ kept, y > 0) →
      isConsecSumDesc kept target acc len = false →
      ∀ pre : List ℕ, pre ≠ [] → pre <+: kept → len + pre.length ≥ 2 → acc + pre.sum ≠ target := by
  intro kept
  induction kept with
  | nil =>
    intro _ _ _ _ _ pre hne hpre _
    exact (hne (by simpa using hpre)).elim
  | cons h t ih =>
    intro target acc len hpos hc pre hne hpre hlen
    unfold isConsecSumDesc at hc
    dsimp only at hc
    cases pre with
    | nil => exact (hne rfl).elim
    | cons h' t' =>
      obtain ⟨u, hu⟩ := hpre
      simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, ht'⟩ := hu
      by_cases hgt : acc + h' > target
      · simp only [List.sum_cons]; omega
      · by_cases heq : (acc + h' == target && decide (len + 1 ≥ 2)) = true
        · simp only [hgt, ↓reduceIte, heq] at hc
          cases hc
        · have hc' : isConsecSumDesc t target (acc + h') (len + 1) = false := by
            simp only [hgt, ↓reduceIte, heq, Bool.false_eq_true] at hc
            exact hc
          cases t' with
          | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            simp only [List.sum_cons, List.sum_nil]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at heq
            intro hs; exact heq hs (by omega)
          | cons x xs =>
            have hpos' : ∀ y ∈ t, y > 0 := fun y hy => hpos y (List.mem_cons_of_mem h' hy)
            have := ih target (acc + h') (len + 1) hpos' hc' (x :: xs) (by simp) ⟨u, ht'⟩
              (by simp at hlen ⊢; omega)
            simp only [List.sum_cons] at this ⊢; omega

lemma hasConsecSumDesc_sound {kept : List ℕ} {target : ℕ}
    (hc : hasConsecSumDesc kept target = true) :
    ∃ pre suf : List ℕ, pre <:+ kept ∧ suf <+: pre ∧ 2 ≤ suf.length ∧ suf.sum = target := by
  induction kept with
  | nil => simp [hasConsecSumDesc] at hc
  | cons h t ih =>
    unfold hasConsecSumDesc at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with h1 | h2
    · obtain ⟨pre, _, hpre, hlen, hsum⟩ := isConsecSumDesc_sound (h :: t) target 0 0 h1
      exact ⟨h :: t, pre, ⟨[], by simp⟩, hpre, by omega, by omega⟩
    · obtain ⟨pre, suf, hsuf_p, hpre, hlen, hsum⟩ := ih h2
      obtain ⟨v, hv⟩ := hsuf_p
      exact ⟨pre, suf, ⟨h :: v, by simp [hv]⟩, hpre, hlen, hsum⟩

lemma convex_sublist_prefix (h : ℕ) :
    ∀ (u v : List ℕ), v.Sublist u →
      (∀ y ∈ u, y < h) →
      (∀ a ∈ v, ∀ x ∈ u, a ≤ x → x ≤ h → x ∈ v) →
      u.Pairwise (· > ·) → v <+: u := by
  intro u
  induction u with
  | nil => intro v hv _ _ _; cases hv; exact ⟨[], rfl⟩
  | cons a u' ihu =>
    intro v hv hu hcv hpu
    cases hv with
    | cons _ hv' =>
      cases v with
      | nil => exact ⟨a :: u', by simp⟩
      | cons b bs =>
        have hb_in : b ∈ u' := hv'.subset (by simp)
        have hba : b < a := (List.pairwise_cons.mp hpu).1 b hb_in
        have hah : a ≤ h := (hu a (by simp)).le
        have ha_in := hcv b (by simp) a (by simp) hba.le hah
        have ha_lt : a < a := (List.pairwise_cons.mp hpu).1 a (hv'.subset ha_in)
        exact (lt_irrefl a ha_lt).elim
    | cons₂ _ hv' =>
      rename_i bs
      obtain ⟨w, hw⟩ := ihu bs hv' (fun y hy => hu y (List.mem_cons_of_mem a hy))
        (fun b hb x hx hbx hxh => by
          have hmem := hcv b (List.mem_cons_of_mem a hb) x (List.mem_cons_of_mem a hx) hbx hxh
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact (lt_irrefl x ((List.pairwise_cons.mp hpu).1 x hx)).elim
          · exact hmem')
        (List.pairwise_cons.mp hpu).2
      exact ⟨w, by simp [hw]⟩

lemma hasConsecSumDesc_complete {kept : List ℕ} {target : ℕ}
    (hpos : ∀ y ∈ kept, y > 0) (hc : hasConsecSumDesc kept target = false) :
    ∀ sub : List ℕ, sub.Sublist kept →
      (∀ a ∈ sub, ∀ b ∈ sub, ∀ x ∈ kept, a ≤ x → x ≤ b → x ∈ sub) →
      kept.Pairwise (· > ·) → 2 ≤ sub.length → sub.sum ≠ target := by
  intro sub hsub hconv hpw hlen
  induction kept generalizing sub with
  | nil => cases hsub; simp at hlen
  | cons h t ih =>
    unfold hasConsecSumDesc at hc
    simp only [Bool.or_eq_false_iff] at hc
    obtain ⟨h1, h2⟩ := hc
    have hpwt : t.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hpost : ∀ y ∈ t, y > 0 := fun y hy => hpos y (List.mem_cons_of_mem h hy)
    cases hsub with
    | cons _ hs =>
      exact ih hpost h2 sub hs (fun a ha b hb x hx => hconv a ha b hb x (List.mem_cons_of_mem h hx)) hpwt hlen
    | cons₂ _ hs =>
      rename_i sub'
      have hlt_all : ∀ y ∈ t, y < h := (List.pairwise_cons.mp hpw).1
      obtain ⟨w, hw⟩ := convex_sublist_prefix h t sub' hs hlt_all
        (fun a ha x hx hax hxh => by
          have := hconv a (List.mem_cons_of_mem h ha) h (by simp) x (List.mem_cons_of_mem h hx) hax hxh
          rcases List.mem_cons.mp this with hxh | hm
          · exact (lt_irrefl h (hxh ▸ hlt_all x hx)).elim
          · exact hm)
        hpwt
      have hpre : h :: sub' <+: h :: t := ⟨w, by simp [hw]⟩
      have := isConsecSumDesc_complete (h :: t) target 0 0 hpos h1 (h :: sub') (by simp) hpre (by omega)
      simpa using this

lemma greedyAux_spec (cands kept : List ℕ)
    (hc_pw : cands.Pairwise (· < ·)) (hc_pos : ∀ x ∈ cands, x > 0)
    (hk_pw : kept.Pairwise (· > ·)) (hk_pos : ∀ y ∈ kept, y > 0)
    (hsep : ∀ y ∈ kept, ∀ x ∈ cands, y < x)
    (hk_csf : ∀ sub : List ℕ, sub.Sublist kept →
      (∀ a ∈ sub, ∀ b ∈ sub, ∀ x ∈ kept, a ≤ x → x ≤ b → x ∈ sub) →
      2 ≤ sub.length → sub.sum ∉ kept) :
    let out := greedyAux cands kept
    out.Pairwise (· > ·) ∧
    (∀ x ∈ out, x ∈ kept ∨ x ∈ cands) ∧
    (∀ x ∈ kept, x ∈ out) ∧
    (∀ sub : List ℕ, sub.Sublist out →
      (∀ a ∈ sub, ∀ b ∈ sub, ∀ x ∈ out, a ≤ x → x ≤ b → x ∈ sub) →
      2 ≤ sub.length → sub.sum ∉ out) ∧
    (∀ z ∈ cands, z ∉ out →
      ∃ m n, 2 ≤ (Finset.Icc m n ∩ out.toFinset).card ∧
             (∀ w ∈ Finset.Icc m n ∩ out.toFinset, w < z) ∧
             ∑ w ∈ Finset.Icc m n ∩ out.toFinset, w = z) := by
  induction cands generalizing kept with
  | nil =>
    exact ⟨hk_pw, fun x hx => Or.inl hx, fun _ h => h, hk_csf, fun _ h => by simp at h⟩
  | cons x xs ih =>
    have hxs_pw : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hc_pw).2
    have hxs_gt : ∀ z ∈ xs, x < z := (List.pairwise_cons.mp hc_pw).1
    have hxs_pos : ∀ z ∈ xs, z > 0 := fun z hz => hc_pos z (List.mem_cons_of_mem x hz)
    have hsep_xs : ∀ y ∈ kept, ∀ z ∈ xs, y < z := fun y hy z hz => hsep y hy z (List.mem_cons_of_mem x hz)
    unfold greedyAux
    by_cases hbad : hasConsecSumDesc kept x = true
    · simp only [hbad, ↓reduceIte]
      obtain ⟨hpw', hsub', hkeep', hcsf', hdel'⟩ := ih kept hxs_pw hxs_pos hk_pw hk_pos hsep_xs hk_csf
      refine ⟨hpw', fun y hy => (hsub' y hy).imp_right (List.mem_cons_of_mem x), hkeep', hcsf', ?_⟩
      intro z hz hzn
      rcases List.mem_cons.mp hz with rfl | hzs
      · obtain ⟨pre, suf, hsuf_p, hpre_s, hlen, hsum⟩ := hasConsecSumDesc_sound hbad
        have hsuf_sub : suf.Sublist kept := hpre_s.sublist.trans hsuf_p.sublist
        have hne_f : suf.toFinset.Nonempty := by
          cases suf with
          | nil => simp at hlen
          | cons a _ => exact ⟨a, List.mem_toFinset.mpr (by simp)⟩
        let m := suf.toFinset.min' hne_f
        let n := suf.toFinset.max' hne_f
        have hwin_eq : Finset.Icc m n ∩ (greedyAux xs kept).toFinset = suf.toFinset := by
          ext w; simp only [Finset.mem_inter, Finset.mem_Icc, List.mem_toFinset]
          constructor
          · rintro ⟨⟨hmw, hwn⟩, hwout⟩
            have hwk : w ∈ kept := by
              rcases hsub' w hwout with hk | hx'
              · exact hk
              · have hnm : n < z := hsep n (hsuf_sub.subset (List.mem_toFinset.mp (Finset.max'_mem suf.toFinset hne_f))) z (by simp)
                have hzw : z < w := hxs_gt w hx'
                omega
            obtain ⟨u, hu⟩ := hsuf_p
            obtain ⟨v, hv⟩ := hpre_s
            have hl_eq : u ++ suf ++ v = kept := by rw [List.append_assoc, hv, hu]
            rw [← hl_eq] at hk_pw hwk
            rw [List.mem_append, List.mem_append] at hwk
            have hpb := List.pairwise_append.mp hk_pw
            have hpb2 := List.pairwise_append.mp hpb.1
            rcases hwk with (hwu | hws) | hwv
            · have := hpb2.2.2 w hwu n (List.mem_toFinset.mp (Finset.max'_mem suf.toFinset hne_f)); omega
            · exact hws
            · have := hpb.2.2 m (List.mem_append_right u (List.mem_toFinset.mp (Finset.min'_mem suf.toFinset hne_f))) w hwv; omega
          · intro hw
            exact ⟨⟨Finset.min'_le _ w (List.mem_toFinset.mpr hw), Finset.le_max' _ w (List.mem_toFinset.mpr hw)⟩,
              hkeep' w (hsuf_sub.subset hw)⟩
        have hsuf_nd : suf.Nodup := (hk_pw.sublist hsuf_sub).imp ne_of_gt
        refine ⟨m, n, ?_, ?_, ?_⟩
        · rw [hwin_eq, List.toFinset_card_of_nodup hsuf_nd]; exact hlen
        · intro w hw; rw [hwin_eq, List.mem_toFinset] at hw; exact hsep w (hsuf_sub.subset hw) z (by simp)
        · rw [hwin_eq, List.sum_toFinset (fun x => x) hsuf_nd]; simpa using hsum
      · exact hdel' z hzs hzn
    · have hbadF : hasConsecSumDesc kept x = false := by
        cases hh : hasConsecSumDesc kept x with
        | true => exact (hbad hh).elim
        | false => rfl
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
      have hk'_pw : (x :: kept).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun y hy => hsep y hy x (by simp), hk_pw⟩
      have hk'_pos : ∀ y ∈ x :: kept, y > 0 := by
        intro y hy; rcases List.mem_cons.mp hy with hyeq | hyk
        · exact hyeq ▸ hc_pos x (by simp)
        · exact hk_pos y hyk
      have hsep' : ∀ y ∈ x :: kept, ∀ z ∈ xs, y < z := by
        intro y hy z hz; rcases List.mem_cons.mp hy with rfl | hyk
        · exact hxs_gt z hz
        · exact hsep_xs y hyk z hz
      have hk'_csf : ∀ sub : List ℕ, sub.Sublist (x :: kept) →
          (∀ a ∈ sub, ∀ b ∈ sub, ∀ y ∈ x :: kept, a ≤ y → y ≤ b → y ∈ sub) →
          2 ≤ sub.length → sub.sum ∉ x :: kept := by
        intro sub hsub hconv hlen hmem
        cases hsub with
        | cons _ hs =>
          rcases List.mem_cons.mp hmem with hsumx | hsumk
          · exact hasConsecSumDesc_complete hk_pos hbadF sub hs
              (fun a ha b hb y hy => hconv a ha b hb y (List.mem_cons_of_mem x hy)) hk_pw hlen hsumx
          · exact hk_csf sub hs
              (fun a ha b hb y hy => hconv a ha b hb y (List.mem_cons_of_mem x hy)) hlen hsumk
        | cons₂ _ hs =>
          rename_i sub'
          have hsum_gt : x < (x :: sub').sum := by
            simp only [List.sum_cons]
            cases sub' with
            | nil => simp at hlen
            | cons a _ =>
              have : a > 0 := hk_pos a (hs.subset (by simp))
              simp only [List.sum_cons]; omega
          rcases List.mem_cons.mp hmem with hsumx | hsumk
          · omega
          · have : (x :: sub').sum < x := hsep _ hsumk x (by simp)
            omega
      obtain ⟨hpw', hsub', hkeep', hcsf', hdel'⟩ := ih (x :: kept) hxs_pw hxs_pos hk'_pw hk'_pos hsep' hk'_csf
      refine ⟨hpw', ?_, fun y hy => hkeep' y (List.mem_cons_of_mem x hy), hcsf', ?_⟩
      · intro y hy; rcases hsub' y hy with h | h
        · rcases List.mem_cons.mp h with rfl | hk
          · exact Or.inr (by simp)
          · exact Or.inl hk
        · exact Or.inr (List.mem_cons_of_mem x h)
      · intro z hz hzn
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact (hzn (hkeep' z (by simp))).elim
        · exact hdel' z hzs hzn

lemma sort_pairwise_lt (T : Finset ℕ) : (T.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have h2 : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have hnd : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons a t ih =>
      intro hle hnd
      rw [List.pairwise_cons] at hle
      rw [List.nodup_cons] at hnd
      exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hle.2 hnd.2⟩
  exact hnd _ h1 h2

lemma greedySet_props {T : Finset ℕ} (hpos : ∀ x ∈ T, 0 < x) :
    greedySet T ⊆ T ∧
    Erdos867V2.ConsecutiveSumFree (greedySet T) ∧
    ∀ z ∈ T \ greedySet T,
      ∃ m n, 2 ≤ (Finset.Icc m n ∩ greedySet T).card ∧
             (∀ w ∈ Finset.Icc m n ∩ greedySet T, w < z) ∧
             ∑ w ∈ Finset.Icc m n ∩ greedySet T, w = z := by
  have hs := greedyAux_spec (T.sort (· ≤ ·)) [] (sort_pairwise_lt T)
    (fun x hx => hpos x ((Finset.mem_sort (· ≤ ·)).mp hx)) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hpw, hsub, _, hcsf, hdel⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have := hsub x (List.mem_toFinset.mp hx)
    simp only [List.not_mem_nil, false_or] at this
    exact (Finset.mem_sort (· ≤ ·)).mp this
  · intro m n hcard hmem
    set W := Finset.Icc m n ∩ greedySet T
    let sub := (greedyAux (T.sort (· ≤ ·)) []).filter (fun x => decide (m ≤ x ∧ x ≤ n))
    have hsub_sl : sub.Sublist (greedyAux (T.sort (· ≤ ·)) []) := List.filter_sublist
    have hsub_mem : ∀ x, x ∈ sub ↔ x ∈ W := by
      intro x; simp [sub, W, greedySet, Finset.mem_inter, Finset.mem_Icc]; tauto
    have hsub_nd : sub.Nodup := (hpw.sublist hsub_sl).imp ne_of_gt
    have hsub_eq : sub.toFinset = W := by ext x; simp [hsub_mem]
    have hlen : 2 ≤ sub.length := by
      rw [← List.toFinset_card_of_nodup hsub_nd, hsub_eq]; exact hcard
    have hsum : sub.sum = ∑ w ∈ W, w := by
      rw [← hsub_eq, List.sum_toFinset (fun x => x) hsub_nd]; simp
    have hconv : ∀ a ∈ sub, ∀ b ∈ sub, ∀ x ∈ greedyAux (T.sort (· ≤ ·)) [], a ≤ x → x ≤ b → x ∈ sub := by
      intro a ha b hb x hx hax hxb
      have ha' := (Finset.mem_inter.mp ((hsub_mem a).mp ha)).1
      have hb' := (Finset.mem_inter.mp ((hsub_mem b).mp hb)).1
      simp only [Finset.mem_Icc] at ha' hb'
      exact (hsub_mem x).mpr (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, List.mem_toFinset.mpr hx⟩)
    rw [← hsum] at hmem
    exact hcsf sub hsub_sl hconv hlen (List.mem_toFinset.mp hmem)
  · intro z hz
    obtain ⟨hzT, hzn⟩ := Finset.mem_sdiff.mp hz
    exact hdel z ((Finset.mem_sort (· ≤ ·)).mpr hzT) (fun h => hzn (List.mem_toFinset.mpr h))

/-! ## 5. Uniqueness Lemmas & Directed Type-1 / Depth-1 Type-2 Charging -/

lemma eq_of_upper_card_eq {U S₁ S₂ : Finset ℕ} (h1 : S₁ ⊆ U) (h2 : S₂ ⊆ U)
    (hcard : S₁.card = S₂.card)
    (hu1 : ∀ a ∈ S₁, ∀ x ∈ U, a ≤ x → x ∈ S₁)
    (hu2 : ∀ a ∈ S₂, ∀ x ∈ U, a ≤ x → x ∈ S₂) : S₁ = S₂ := by
  by_cases h12 : S₁ ⊆ S₂
  · exact Finset.eq_of_subset_of_card_le h12 hcard.symm.le
  · obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp h12
    have h21 : S₂ ⊆ S₁ := fun b hb2 => by
      rcases le_total a b with hab | hba
      · exact hu1 a ha1 b (h2 hb2) hab
      · exact (ha2 (hu2 b hb2 a (h1 ha1) hba)).elim
    exact (Finset.eq_of_subset_of_card_le h21 hcard.le).symm

lemma eq_of_lower_card_eq {U S₁ S₂ : Finset ℕ} (h1 : S₁ ⊆ U) (h2 : S₂ ⊆ U)
    (hcard : S₁.card = S₂.card)
    (hl1 : ∀ a ∈ S₁, ∀ x ∈ U, x ≤ a → x ∈ S₁)
    (hl2 : ∀ a ∈ S₂, ∀ x ∈ U, x ≤ a → x ∈ S₂) : S₁ = S₂ := by
  by_cases h12 : S₁ ⊆ S₂
  · exact Finset.eq_of_subset_of_card_le h12 hcard.symm.le
  · obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp h12
    have h21 : S₂ ⊆ S₁ := fun b hb2 => by
      rcases le_total a b with hab | hba
      · exact (ha2 (hl2 b hb2 a (h1 ha1) hab)).elim
      · exact hl1 a ha1 b (h2 hb2) hba
    exact (Finset.eq_of_subset_of_card_le h21 hcard.le).symm

lemma block_eq_of_cut {A : Finset ℕ} {m₁ n₁ m₂ n₂ cut k r : ℕ}
    (h1c : (Finset.Icc m₁ n₁ ∩ A).card = k) (h2c : (Finset.Icc m₂ n₂ ∩ A).card = k)
    (h1r : ((Finset.Icc m₁ n₁ ∩ A).filter (· > cut)).card = r)
    (h2r : ((Finset.Icc m₂ n₂ ∩ A).filter (· > cut)).card = r)
    (hr_pos : 0 < r) (hl_pos : 0 < k - r) :
    Finset.Icc m₁ n₁ ∩ A = Finset.Icc m₂ n₂ ∩ A := by
  set W₁ := Finset.Icc m₁ n₁ ∩ A
  set W₂ := Finset.Icc m₂ n₂ ∩ A
  have h1l : (W₁.filter (fun x => ¬ x > cut)).card = k - r := by
    have := Finset.card_filter_add_card_filter_not (s := W₁) (p := (· > cut)); omega
  have h2l : (W₂.filter (fun x => ¬ x > cut)).card = k - r := by
    have := Finset.card_filter_add_card_filter_not (s := W₂) (p := (· > cut)); omega
  have h1R_ne : (W₁.filter (· > cut)).Nonempty := Finset.card_pos.mp (by omega)
  have h2R_ne : (W₂.filter (· > cut)).Nonempty := Finset.card_pos.mp (by omega)
  have h1L_ne : (W₁.filter (fun x => ¬ x > cut)).Nonempty := Finset.card_pos.mp (by omega)
  have h2L_ne : (W₂.filter (fun x => ¬ x > cut)).Nonempty := Finset.card_pos.mp (by omega)
  have hReq : W₁.filter (· > cut) = W₂.filter (· > cut) := by
    apply eq_of_lower_card_eq (U := A.filter (· > cut))
    · intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, h2⟩
    · intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, h2⟩
    · omega
    · intro a ha x hx hxa
      obtain ⟨l, hl⟩ := h1L_ne
      obtain ⟨haW, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hlW, hlc⟩ := Finset.mem_filter.mp hl
      have haI := Finset.mem_Icc.mp (Finset.mem_inter.mp haW).1
      have hlI := Finset.mem_Icc.mp (Finset.mem_inter.mp hlW).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩, hxc⟩
    · intro a ha x hx hxa
      obtain ⟨l, hl⟩ := h2L_ne
      obtain ⟨haW, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hlW, hlc⟩ := Finset.mem_filter.mp hl
      have haI := Finset.mem_Icc.mp (Finset.mem_inter.mp haW).1
      have hlI := Finset.mem_Icc.mp (Finset.mem_inter.mp hlW).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩, hxc⟩
  have hLeq : W₁.filter (fun x => ¬ x > cut) = W₂.filter (fun x => ¬ x > cut) := by
    apply eq_of_upper_card_eq (U := A.filter (fun x => ¬ x > cut))
    · intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, h2⟩
    · intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).2, h2⟩
    · omega
    · intro a ha x hx hax
      obtain ⟨b, hb⟩ := h1R_ne
      obtain ⟨haW, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hbW, hbc⟩ := Finset.mem_filter.mp hb
      have haI := Finset.mem_Icc.mp (Finset.mem_inter.mp haW).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_inter.mp hbW).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩, hxc⟩
    · intro a ha x hx hax
      obtain ⟨b, hb⟩ := h2R_ne
      obtain ⟨haW, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hbW, hbc⟩ := Finset.mem_filter.mp hb
      have haI := Finset.mem_Icc.mp (Finset.mem_inter.mp haW).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_inter.mp hbW).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩, hxc⟩
  ext x
  by_cases hc : x > cut
  · have hx := Finset.ext_iff.mp hReq x; simp only [Finset.mem_filter, hc, and_true] at hx; exact hx
  · have hx := Finset.ext_iff.mp hLeq x; simp only [Finset.mem_filter, hc, not_false_eq_true, and_true] at hx; exact hx

lemma mem_type1List_iff {rows : List Row} {split jMax a k r : ℕ} :
    (a, k, r) ∈ type1List rows split jMax ↔
      a < split ∧ 2 ≤ k ∧ k ≤ jMax ∧ isType1 rows a k r = true := by
  unfold type1List
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', dk, hdk, dr, hdr, h⟩
    split_ifs at h with ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ha', by omega, by omega, ht⟩
  · rintro ⟨ha, hk1, hk2, ht⟩
    have hrt : 1 ≤ r ∧ r < k := by
      unfold isType1 at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact ⟨ht.1.1, ht.1.2⟩
    exact ⟨a, ha, k - 2, by omega, r - 1, by omega, by
      simp only [show k - 2 + 2 = k by omega, show r - 1 + 1 = r by omega, ht, ↓reduceIte]⟩

lemma mem_type1HalfList_iff {rows : List Row} {split jMax a k r : ℕ} :
    (a, k, r) ∈ type1HalfList rows split jMax ↔
      a < split ∧ 2 ≤ k ∧ k ≤ jMax ∧ isType1Half rows a k r = true := by
  unfold type1HalfList
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', dk, hdk, dr, hdr, h⟩
    split_ifs at h with ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ha', by omega, by omega, ht⟩
  · rintro ⟨ha, hk1, hk2, ht⟩
    have hrt : 1 ≤ r ∧ r < k := by
      unfold isType1Half at ht; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact ⟨ht.1.1, ht.1.2⟩
    exact ⟨a, ha, k - 2, by omega, r - 1, by omega, by
      simp only [show k - 2 + 2 = k by omega, show r - 1 + 1 = r by omega, ht, ↓reduceIte]⟩

lemma mem_type2List_iff {rows : List Row} {split jMax : ℕ} {t : ℕ × ℕ × ℕ} {k₂ pLeft : ℕ} :
    (t, k₂, pLeft) ∈ type2List rows split jMax ↔
      t ∈ type1HalfList rows split jMax ∧ 2 ≤ k₂ ∧ k₂ ≤ jMax ∧ 1 ≤ pLeft ∧ pLeft < k₂ ∧
      let (sNum, sDen) := type1Bound rows t
      let rc := uEffRow rows split sNum sDen
      pLeft * rc.un * sDen + (k₂ - pLeft) * sNum * rc.ud < rc.ud * sDen := by
  unfold type2List type2ChildrenOf
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨t', ht', dk, hdk, dp, hdp, h⟩
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [decide_eq_true_eq] at hlt
    exact ⟨ht', by omega, by omega, by omega, by omega, hlt⟩
  · rintro ⟨ht, hk1, hk2, hp1, hp2, hlt⟩
    refine ⟨t, ht, k₂ - 2, by omega, pLeft - 1, by omega, ?_⟩
    simp only [show k₂ - 2 + 2 = k₂ by omega, show pLeft - 1 + 1 = pLeft by omega,
      decide_eq_true hlt, ↓reduceIte]

lemma uEffRow_le_of_row {rows : List Row} {split jMax sNum sDen c : ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hc : c < split)
    (hvgt : sNum * (rows.getD c defaultRow).vd < (rows.getD c defaultRow).vn * sDen) :
    (uEffRow rows split sNum sDen).un * (rows.getD c defaultRow).ud ≤
    (rows.getD c defaultRow).un * (uEffRow rows split sNum sDen).ud ∧
    0 < (uEffRow rows split sNum sDen).ud := by
  obtain ⟨_, hslt, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  unfold uEffRow
  cases hopt : (List.range split).find? (fun c' =>
      let rc := rows.getD c' defaultRow
      decide (sNum * rc.vd < rc.vn * sDen)) with
  | none =>
    have hf := List.find?_eq_none.mp hopt c (List.mem_range.mpr hc)
    simp only [decide_eq_true_eq] at hf
    exact (hf hvgt).elim
  | some idx =>
    dsimp only
    have hidx_lt : idx < split := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
    have hidx_le : idx ≤ c := by
      by_contra hgt; push_neg at hgt
      obtain ⟨_, pref, suf, happ, hnone⟩ := List.find?_eq_some_iff_append.mp hopt
      have hpw : (List.range split).Pairwise (· < ·) := List.pairwise_lt_range
      rw [happ] at hpw
      have hc_in : c ∈ pref := by
        have hmem : c ∈ pref ++ idx :: suf := by rw [← happ]; exact List.mem_range.mpr hc
        rw [List.mem_append, List.mem_cons] at hmem
        rcases hmem with hp | rfl | hs
        · exact hp
        · omega
        · have := (List.pairwise_append.mp hpw).2.1
          have := (List.pairwise_cons.mp this).1 c hs
          omega
      have hf := hnone c hc_in
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf
      exact (hf hvgt).elim
    exact ⟨chain_u_le hv hidx_le (by omega), (hall idx (by omega)).1⟩

/-- Helper: given a cut element `d'` and a row `a`, a Type-2 bound check. -/
lemma sum_split_lt_mul {W : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    {aN aD bN bD z N p q : ℕ}
    (ha_ne : (W.filter P).Nonempty) (hb_ne : (W.filter (fun w => ¬ P w)).Nonempty)
    (ha_c : (W.filter P).card = p) (hb_c : (W.filter (fun w => ¬ P w)).card = q)
    (hsum : ∑ w ∈ W, w = z)
    (ha_lb : ∀ w ∈ W.filter P, aN * N < w * aD)
    (hb_lb : ∀ w ∈ W.filter (fun w => ¬ P w), bN * N < w * bD)
    (haD : 0 < aD) (hbD : 0 < bD) :
    (p * aN * bD + q * bN * aD) * N < z * (aD * bD) := by
  have h1 : p * (aN * N) < (∑ w ∈ W.filter P, w) * aD := by
    rw [Finset.sum_mul, ← ha_c, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty ha_ne ha_lb
  have h2 : q * (bN * N) < (∑ w ∈ W.filter (fun w => ¬ P w), w) * bD := by
    rw [Finset.sum_mul, ← hb_c, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hb_ne hb_lb
  have hsp : (∑ w ∈ W.filter P, w) + (∑ w ∈ W.filter (fun w => ¬ P w), w) = z := by
    rw [← hsum]; exact Finset.sum_filter_add_sum_filter_not W P id
  calc (p * aN * bD + q * bN * aD) * N
      = (p * (aN * N)) * bD + (q * (bN * N)) * aD := by ring
    _ < ((∑ w ∈ W.filter P, w) * aD) * bD + ((∑ w ∈ W.filter (fun w => ¬ P w), w) * bD) * aD :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 hbD) (Nat.mul_lt_mul_of_pos_right h2 haD)
    _ = ((∑ w ∈ W.filter P, w) + (∑ w ∈ W.filter (fun w => ¬ P w), w)) * (aD * bD) := by ring
    _ = z * (aD * bD) := by rw [hsp]

/-- **Main Tight Deletion Bound (`|T \ greedySet T| ≤ |type1List| + |type2List|`)** -/
theorem del_card_le {rows : List Row} {split jMax N : ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hd1 : checkDepth1Only rows split jMax = true) :
    (unionRows rows N \ greedySet (unionRows rows N)).card ≤
      (type1List rows split jMax).length + (type2List rows split jMax).length := by
  classical
  obtain ⟨hsp_pos, hslt, hjm_pos, hall, _, _, _, hlo, hhi⟩ := checkRowsValid_unpack hv
  set T := unionRows rows N
  set A := greedySet T
  set Del := T \ A
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hx)).1
  obtain ⟨hA_sub, _, hdel_wit⟩ := greedySet_props hTpos
  have hrow_of_witness : ∀ z ∈ Del,
      ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
        (Finset.Icc m n ∩ A).card ≤ jMax ∧
        (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
        (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
          (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset N) := by
    intro z hz
    obtain ⟨m, n, hc2, hltz, hsum⟩ := hdel_wit z hz
    set W := Finset.Icc m n ∩ A
    have hWsubT : W ⊆ T := Finset.inter_subset_right.trans hA_sub
    have hzN : z ≤ N := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N (Finset.mem_sdiff.mp hz).1)).2
    have hcj : W.card ≤ jMax := card_le_jMax_of_sum_le hv hWsubT (by omega)
    have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    set w0 := W.min' hne
    obtain ⟨a, ⟨ha_lt, hw0_row⟩, _⟩ := unique_row_of_mem hv (hWsubT (Finset.min'_mem W hne))
    have ha_split : a < split := by
      by_contra hge; push_neg at hge
      have hbd := (row_strict_bounds (hall a ha_lt).1 (hall a ha_lt).2.1 hw0_row).1
      have hha := hhi a hge ha_lt
      have huda : 0 < (rows.getD a defaultRow).ud := (hall a ha_lt).1
      have hw0_half : N < 2 * w0 := by
        have h1 : N * (rows.getD a defaultRow).ud ≤ 2 * (rows.getD a defaultRow).un * N := by
          calc N * (rows.getD a defaultRow).ud = (rows.getD a defaultRow).ud * N := mul_comm _ _
            _ ≤ (2 * (rows.getD a defaultRow).un) * N := Nat.mul_le_mul_right N hha
        have h2 : 2 * (rows.getD a defaultRow).un * N < 2 * w0 * (rows.getD a defaultRow).ud := by
          have := Nat.mul_lt_mul_of_pos_left hbd (by omega : 0 < 2); linarith
        exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
      have hsum_ge : 2 * w0 ≤ ∑ w ∈ W, w := by
        have := Finset.card_nsmul_le_sum W id w0 (fun w hw => Finset.min'_le W w hw)
        simp only [smul_eq_mul, id_eq] at this
        exact le_trans (Nat.mul_le_mul_right w0 hc2) this
      omega
    exact ⟨a, m, n, ha_split, hc2, hcj, hltz, hsum, fun _ => hw0_row⟩
  have hgt_cut_of_row_gt : ∀ {a b w : ℕ}, a < b → b < rows.length →
      w ∈ (rows.getD b defaultRow).toFinset N →
      (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w := by
    intro a b w hab hb hw
    have h1 := (row_strict_bounds (hall b hb).1 (hall b hb).2.1 hw).1
    have h2 := chain_le hv a b hab hb
    have hcut := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * N) (rows.getD a defaultRow).vd
    have hvda := (hall a (by omega)).2.1
    have hudb := (hall b hb).1
    have hmul : ((rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd) *
        ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) <
        w * ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) := by
      calc _ = ((rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd * (rows.getD a defaultRow).vd) *
                (rows.getD b defaultRow).ud := by ring
        _ ≤ ((rows.getD a defaultRow).vn * N) * (rows.getD b defaultRow).ud := Nat.mul_le_mul_right _ hcut
        _ = ((rows.getD a defaultRow).vn * (rows.getD b defaultRow).ud) * N := by ring
        _ ≤ ((rows.getD b defaultRow).un * (rows.getD a defaultRow).vd) * N := Nat.mul_le_mul_right _ h2
        _ = ((rows.getD b defaultRow).un * N) * (rows.getD a defaultRow).vd := by ring
        _ < (w * (rows.getD b defaultRow).ud) * (rows.getD a defaultRow).vd := Nat.mul_lt_mul_of_pos_right h1 hvda
        _ = w * ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let hasCross (z : ℕ) : Prop :=
    ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
      (Finset.Icc m n ∩ A).card ≤ jMax ∧
      (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
      ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
      (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
        (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset N) ∧
      ∃ w ∈ Finset.Icc m n ∩ A, (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w
  let Del1 := Del.filter hasCross
  let Del2 := Del.filter (fun z => ¬ hasCross z)
  have hpart : Del1.card + Del2.card = Del.card := Finset.card_filter_add_card_filter_not _
  -- Step A: Cross-boundary witnesses map into `type1List` with strict lower bound.
  have hcross_triple : ∀ z ∈ Del1,
      ∃ a m n r, (a, (Finset.Icc m n ∩ A).card, r) ∈ type1List rows split jMax ∧
        (Finset.Icc m n ∩ A).card ≤ jMax ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
        (type1Bound rows (a, (Finset.Icc m n ∩ A).card, r)).1 * N <
          z * (type1Bound rows (a, (Finset.Icc m n ∩ A).card, r)).2 ∧
        1 ≤ r ∧ r < (Finset.Icc m n ∩ A).card ∧
        ((Finset.Icc m n ∩ A).filter (· > (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd)).card = r := by
    intro z hz
    obtain ⟨hzDel, a, m, n, ha, hc2, hcj, hltz, hsum, hw0_fn, wHi, hwHi_W, hwHi_gt⟩ := Finset.mem_filter.mp hz
    set W := Finset.Icc m n ∩ A
    set cut := (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd
    set r := (W.filter (· > cut)).card
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    have hw0_a := hw0_fn hW_ne
    have hw0_le_cut : W.min' hW_ne ≤ cut := (Row.mem_toFinset.mp hw0_a).2.1
    have hR_ne : (W.filter (· > cut)).Nonempty := ⟨wHi, Finset.mem_filter.mpr ⟨hwHi_W, hwHi_gt⟩⟩
    have hL_ne : (W.filter (fun w => ¬ w > cut)).Nonempty :=
      ⟨W.min' hW_ne, Finset.mem_filter.mpr ⟨Finset.min'_mem W hW_ne, by omega⟩⟩
    have hr_pos : 1 ≤ r := Finset.card_pos.mpr hR_ne
    have hsum_lr : (W.filter (fun w => ¬ w > cut)).card + r = W.card := by
      have := Finset.card_filter_add_card_filter_not (s := W) (p := (· > cut)); omega
    have hL_pos : 1 ≤ (W.filter (fun w => ¬ w > cut)).card := Finset.card_pos.mpr hL_ne
    have hr_lt : r < W.card := by omega
    have huda := (hall a (by omega)).1
    have hvda := (hall a (by omega)).2.1
    have huda1 := (hall (a + 1) (by omega)).1
    have hL_lb : ∀ w ∈ W.filter (fun w => ¬ w > cut),
        (rows.getD a defaultRow).un * N < w * (rows.getD a defaultRow).ud := by
      intro w hw
      obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
      obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hwW).2)
      have hw0_le_w : W.min' hW_ne ≤ w := Finset.min'_le W w hwW
      have hab : a ≤ b := by
        by_contra hlt; push_neg at hlt
        exact (not_lt_of_ge hw0_le_w) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
      have hba : b ≤ a := by
        by_contra hgt; push_neg at hgt
        exact hwle (hgt_cut_of_row_gt hgt hb_lt hwb)
      have hbeq : b = a := by omega
      subst hbeq
      exact (row_strict_bounds huda hvda hwb).1
    have hR_lb : ∀ w ∈ W.filter (· > cut),
        (rows.getD (a + 1) defaultRow).un * N < w * (rows.getD (a + 1) defaultRow).ud := by
      intro w hw
      obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
      obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hwW).2)
      have hab : a + 1 ≤ b := by
        by_contra hle; push_neg at hle
        rcases Nat.eq_or_lt_of_le (show b ≤ a by omega) with rfl | hlt
        · have := (Row.mem_toFinset.mp hwb).2.1; omega
        · have := elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a
          have := Finset.min'_le W w hwW; omega
      have hu := chain_u_le hv hab hb_lt
      have hws := (row_strict_bounds (hall b hb_lt).1 (hall b hb_lt).2.1 hwb).1
      have hmul : (rows.getD (a + 1) defaultRow).un * N * (rows.getD b defaultRow).ud <
          w * (rows.getD (a + 1) defaultRow).ud * (rows.getD b defaultRow).ud := by
        calc _ = ((rows.getD (a + 1) defaultRow).un * (rows.getD b defaultRow).ud) * N := by ring
          _ ≤ ((rows.getD b defaultRow).un * (rows.getD (a + 1) defaultRow).ud) * N := Nat.mul_le_mul_right _ hu
          _ = ((rows.getD b defaultRow).un * N) * (rows.getD (a + 1) defaultRow).ud := by ring
          _ < (w * (rows.getD b defaultRow).ud) * (rows.getD (a + 1) defaultRow).ud := Nat.mul_lt_mul_of_pos_right hws huda1
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hsbd := sum_split_lt_mul (P := (fun w => ¬ w > cut))
      hL_ne (by
        have heq : W.filter (fun w => ¬¬ w > cut) = W.filter (· > cut) := by ext w; simp
        rwa [heq])
      (show (W.filter (fun w => ¬ w > cut)).card = W.card - r by omega)
      (by
        have heq : W.filter (fun w => ¬¬ w > cut) = W.filter (· > cut) := by ext w; simp
        rw [heq])
      hsum hL_lb (by
        intro w hw
        have heq : W.filter (fun w => ¬¬ w > cut) = W.filter (· > cut) := by ext w; simp
        exact hR_lb w (by rwa [heq] at hw)) huda huda1
    have hzT := (Finset.mem_sdiff.mp hzDel).1
    have hzN : z ≤ N := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hzT)).2
    have hNpos : 0 < N := by
      have := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hzT)).1; omega
    have hlt1 : (W.card - r) * (rows.getD a defaultRow).un * (rows.getD (a + 1) defaultRow).ud +
        r * (rows.getD (a + 1) defaultRow).un * (rows.getD a defaultRow).ud <
        (rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud := by
      have hmul : _ * N < ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud) * N :=
        lt_of_lt_of_le hsbd (by calc z * ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud)
            ≤ N * ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud) := Nat.mul_le_mul_right _ hzN
          _ = ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud) * N := mul_comm _ _)
      exact Nat.lt_of_mul_lt_mul_right hmul
    have ht1 : (a, W.card, r) ∈ type1List rows split jMax :=
      mem_type1List_iff.mpr ⟨ha, hc2, hcj, by
        unfold isType1; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hr_pos, hr_lt⟩, hlt1⟩⟩
    exact ⟨a, m, n, r, ht1, hcj, hsum, hsbd, hr_pos, hr_lt, rfl⟩
  choose! fa fm fn fr hfa_t1 _ hfa_sum hfa_bd hfa_rp hfa_rlt hfa_rc using hcross_triple
  have hDel1_inj : ∀ z₁ ∈ Del1, ∀ z₂ ∈ Del1,
      (fa z₁, (Finset.Icc (fm z₁) (fn z₁) ∩ A).card, fr z₁) =
      (fa z₂, (Finset.Icc (fm z₂) (fn z₂) ∩ A).card, fr z₂) → z₁ = z₂ := by
    intro z₁ h1 z₂ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hea, hek, her⟩ := heq
    have hW := block_eq_of_cut (A := A)
      (cut := (rows.getD (fa z₁) defaultRow).vn * N / (rows.getD (fa z₁) defaultRow).vd)
      (k := (Finset.Icc (fm z₁) (fn z₁) ∩ A).card) (r := fr z₁)
      rfl hek.symm (hfa_rc z₁ h1) (by rw [hea, her]; exact hfa_rc z₂ h2)
      (hfa_rp z₁ h1) (by have := hfa_rlt z₁ h1; omega)
    rw [← hfa_sum z₁ h1, ← hfa_sum z₂ h2, hW]
  have hDel1_card : Del1.card ≤ (type1List rows split jMax).length := by
    have hsub : Del1.image (fun z => (fa z, (Finset.Icc (fm z) (fn z) ∩ A).card, fr z)) ⊆
        (type1List rows split jMax).toFinset := by
      intro t ht; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact List.mem_toFinset.mpr (hfa_t1 z hz)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hDel1_inj x hx y hy hxy)] at h1
    exact le_trans h1 (List.toFinset_card_le _)
  -- Step B: Every `z ∈ Del2` has a pure-row witness inside some `a < split`, hence straddles `d' ∈ Del`.
  have hDel2_straddle : ∀ z ∈ Del2,
      ∃ a m n d', a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
        (Finset.Icc m n ∩ A).card ≤ jMax ∧
        (Finset.Icc m n ∩ A) ⊆ (rows.getD a defaultRow).toFinset N ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
        d' ∈ Del ∧ d' < z ∧ d' ∉ A ∧
        d' ∈ (rows.getD a defaultRow).toFinset N ∧
        ((Finset.Icc m n ∩ A).filter (· < d')).Nonempty ∧
        ((Finset.Icc m n ∩ A).filter (· > d')).Nonempty := by
    intro z hz
    obtain ⟨hzDel, hnc⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, m, n, ha, hc2, hcj, hltz, hsum, hw0_fn⟩ := hrow_of_witness z hzDel
    set W := Finset.Icc m n ∩ A
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    have hw0_a := hw0_fn hW_ne
    have hW_a : W ⊆ (rows.getD a defaultRow).toFinset N := by
      intro w hw
      by_cases hgt : (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w
      · exact (hnc ⟨a, m, n, ha, hc2, hcj, hltz, hsum, hw0_fn, w, hw, hgt⟩).elim
      · obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hw).2)
        have hw0_le : W.min' hW_ne ≤ w := Finset.min'_le W w hw
        have hab : a ≤ b := by
          by_contra hlt; push_neg at hlt
          exact (not_lt_of_ge hw0_le) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
        have hba : b ≤ a := by
          by_contra hgt'; push_neg at hgt'
          exact hgt (hgt_cut_of_row_gt hgt' hb_lt hwb)
        have hbeq : b = a := by omega
        subst hbeq; exact hwb
    have hnot_pure : ¬ (∀ x ∈ (rows.getD a defaultRow).toFinset N,
        ∀ p ∈ W, ∀ q ∈ W, p ≤ x → x ≤ q → x ∈ W) := fun hp =>
      checkPureRows_sound hv hpure hplen hjp ha hW_a hp hc2 hcj hsum (Finset.mem_sdiff.mp hzDel).1
    push_neg at hnot_pure
    obtain ⟨d', hd'_a, p, hpW, q, hqW, hpd, hdq, hd'_nW⟩ := hnot_pure
    have hpd_lt : p < d' := by
      by_contra hle; exact hd'_nW (by rwa [show d' = p by omega])
    have hdq_lt : d' < q := by
      by_contra hle; exact hd'_nW (by rwa [show d' = q by omega])
    have hd'_nA : d' ∉ A := by
      intro hdA
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hpW).1).1
      have hq2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hqW).1).2
      exact hd'_nW (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdA⟩)
    have hd'_T : d' ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hd'_a⟩
    have hd'_ltz : d' < z := lt_trans hdq_lt (hltz q hqW)
    exact ⟨a, m, n, d', ha, hc2, hcj, hW_a, hsum, Finset.mem_sdiff.mpr ⟨hd'_T, hd'_nA⟩, hd'_ltz, hd'_nA,
      hd'_a, ⟨p, Finset.mem_filter.mpr ⟨hpW, hpd_lt⟩⟩, ⟨q, Finset.mem_filter.mpr ⟨hqW, hdq_lt⟩⟩⟩
  -- Helper: given `z ∈ Del2` straddling `d' ∈ Del1`, establish `(t, k₂, pLeft) ∈ type2List`.
  have hstrad_t2 : ∀ {z a m n d'}, z ∈ Del → d' ∈ Del1 →
      a < split → 2 ≤ (Finset.Icc m n ∩ A).card → (Finset.Icc m n ∩ A).card ≤ jMax →
      (Finset.Icc m n ∩ A) ⊆ (rows.getD a defaultRow).toFinset N →
      ∑ w ∈ Finset.Icc m n ∩ A, w = z → d' ∉ A →
      d' ∈ (rows.getD a defaultRow).toFinset N →
      ((Finset.Icc m n ∩ A).filter (· < d')).Nonempty →
      ((Finset.Icc m n ∩ A).filter (· > d')).Nonempty →
      let t := (fa d', (Finset.Icc (fm d') (fn d') ∩ A).card, fr d')
      let pLeft := ((Finset.Icc m n ∩ A).filter (· < d')).card
      t ∈ type1HalfList rows split jMax ∧
      (t, (Finset.Icc m n ∩ A).card, pLeft) ∈ type2List rows split jMax ∧
      1 ≤ pLeft ∧ pLeft < (Finset.Icc m n ∩ A).card ∧
      ((Finset.Icc m n ∩ A).filter (· > d')).card = (Finset.Icc m n ∩ A).card - pLeft ∧
      let (sNum, sDen) := type1Bound rows t
      let rc := uEffRow rows split sNum sDen
      (pLeft * rc.un * sDen + ((Finset.Icc m n ∩ A).card - pLeft) * sNum * rc.ud) * N <
        z * (rc.ud * sDen) := by
    intro z a m n d' hzDel hd'_1 ha hc2 hcj hW_a hsum hd'_nA hd'_a hL_ne hR_ne
    set W := Finset.Icc m n ∩ A
    set t := (fa d', (Finset.Icc (fm d') (fn d') ∩ A).card, fr d')
    set sNum := (type1Bound rows t).1
    set sDen := (type1Bound rows t).2
    have hbd_d := hfa_bd d' hd'_1
    have hd'_T : d' ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd'_1).1).1
    have hNpos : 0 < N := by
      have hmem := Finset.mem_Icc.mp (unionRows_subset_Icc hv N hd'_T); omega
    have hd'_half : 2 * d' ≤ N := by
      have hd'_hi := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hd'_a).2
      have hva := hlo a ha
      have hvda := (hall a (by omega)).2.1
      have hmul : 2 * d' * (rows.getD a defaultRow).vd ≤ N * (rows.getD a defaultRow).vd := by
        calc 2 * d' * (rows.getD a defaultRow).vd = 2 * (d' * (rows.getD a defaultRow).vd) := by ring
          _ ≤ 2 * ((rows.getD a defaultRow).vn * N) := Nat.mul_le_mul_left 2 hd'_hi
          _ = (2 * (rows.getD a defaultRow).vn) * N := by ring
          _ ≤ (rows.getD a defaultRow).vd * N := Nat.mul_le_mul_right N hva
          _ = N * (rows.getD a defaultRow).vd := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul hvda
    have ht_half : t ∈ type1HalfList rows split jMax := by
      have ht1 := mem_type1List_iff.mp (hfa_t1 d' hd'_1)
      have hlt_half : 2 * sNum < sDen := by
        have : 2 * sNum * N < sDen * N := by
          calc 2 * sNum * N = 2 * (sNum * N) := by ring
            _ < 2 * (d' * sDen) := Nat.mul_lt_mul_of_pos_left hbd_d (by omega)
            _ = (2 * d') * sDen := by ring
            _ ≤ N * sDen := Nat.mul_le_mul_right sDen hd'_half
            _ = sDen * N := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right this
      exact mem_type1HalfList_iff.mpr ⟨ht1.1, ht1.2.1, ht1.2.2.1, by
        unfold isType1Half; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hfa_rp d' hd'_1, hfa_rlt d' hd'_1⟩, hlt_half⟩⟩
    have hR_eq : W.filter (· > d') = W.filter (fun w => ¬ w < d') := by
      ext w; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hw, hgt⟩; exact ⟨hw, by omega⟩
      · rintro ⟨hw, hng⟩
        refine ⟨hw, ?_⟩
        by_contra hle
        have : w = d' := by omega
        subst this; exact hd'_nA (Finset.mem_inter.mp hw).2
    set pLeft := (W.filter (· < d')).card
    have hsum_lr : pLeft + (W.filter (· > d')).card = W.card := by
      rw [hR_eq]; exact Finset.card_filter_add_card_filter_not _
    have hp_pos : 1 ≤ pLeft := Finset.card_pos.mpr hL_ne
    have hR_pos : 1 ≤ (W.filter (· > d')).card := Finset.card_pos.mpr hR_ne
    have hp_lt : pLeft < W.card := by omega
    have hd'_hi := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hd'_a).2
    have hvgt : sNum * (rows.getD a defaultRow).vd < (rows.getD a defaultRow).vn * sDen := by
      have hmul : sNum * (rows.getD a defaultRow).vd * N < (rows.getD a defaultRow).vn * sDen * N := by
        calc _ = (sNum * N) * (rows.getD a defaultRow).vd := by ring
          _ < (d' * sDen) * (rows.getD a defaultRow).vd := Nat.mul_lt_mul_of_pos_right hbd_d (hall a (by omega)).2.1
          _ = (d' * (rows.getD a defaultRow).vd) * sDen := by ring
          _ ≤ ((rows.getD a defaultRow).vn * N) * sDen := Nat.mul_le_mul_right _ hd'_hi
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    obtain ⟨hueff_le, hueff_ud⟩ := uEffRow_le_of_row hv ha hvgt
    set rc := uEffRow rows split sNum sDen
    have hsDen_pos : 0 < sDen := by
      have ht1 := (mem_type1List_iff.mp (hfa_t1 d' hd'_1)).1
      exact Nat.mul_pos (hall (fa d') (by omega)).1 (hall (fa d' + 1) (by omega)).1
    have hsbd := sum_split_lt_mul (P := (· < d'))
      hL_ne (by rwa [← hR_eq]) rfl
      (by rw [← hR_eq])
      hsum
      (fun w hw => by
        have hws := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 (hW_a (Finset.mem_filter.mp hw).1)).1
        have hmul : rc.un * N * (rows.getD a defaultRow).ud < w * rc.ud * (rows.getD a defaultRow).ud := by
          calc _ = (rc.un * (rows.getD a defaultRow).ud) * N := by ring
            _ ≤ ((rows.getD a defaultRow).un * rc.ud) * N := Nat.mul_le_mul_right _ hueff_le
            _ = ((rows.getD a defaultRow).un * N) * rc.ud := by ring
            _ < (w * (rows.getD a defaultRow).ud) * rc.ud := Nat.mul_lt_mul_of_pos_right hws hueff_ud
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul)
      (fun w hw => by
        rw [← hR_eq] at hw
        have hgt := (Finset.mem_filter.mp hw).2
        exact lt_trans hbd_d (Nat.mul_lt_mul_of_pos_right hgt hsDen_pos))
      hueff_ud hsDen_pos
    have hcard_R : (W.filter (· > d')).card = W.card - pLeft := by omega
    rw [hcard_R] at hsbd
    have hzN : z ≤ N := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N (Finset.mem_sdiff.mp hzDel).1)).2
    have ht2_lt : pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud < rc.ud * sDen := by
      have hmul : (pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud) * N < (rc.ud * sDen) * N :=
        lt_of_lt_of_le hsbd (by calc z * (rc.ud * sDen) ≤ N * (rc.ud * sDen) := Nat.mul_le_mul_right _ hzN
          _ = (rc.ud * sDen) * N := mul_comm _ _)
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact ⟨ht_half, mem_type2List_iff.mpr ⟨ht_half, hc2, hcj, hp_pos, hp_lt, ht2_lt⟩,
      hp_pos, hp_lt, by omega, hsbd⟩
  -- Key Lemma: NO element of `Del2` is `≤ N / 2` (by `checkDepth1Only`)!
  have hno_del2_half : ∀ z ∈ Del2, N < 2 * z := by
    by_contra h
    push_neg at h
    set S := Del2.filter (fun z => 2 * z ≤ N)
    have hSne : S.Nonempty := by obtain ⟨z, hz, hle⟩ := h; exact ⟨z, Finset.mem_filter.mpr ⟨hz, hle⟩⟩
    set z0 := S.min' hSne
    obtain ⟨hz0_2, hz0_half⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    obtain ⟨a, m, n, d', ha, hc2, hcj, hW_a, hsum, hd'_Del, hd'_lt, hd'_nA, hd'_a, hL_ne, hR_ne⟩ :=
      hDel2_straddle z0 hz0_2
    have hd'_1 : d' ∈ Del1 := by
      by_contra hnd1
      have hd'_2 : d' ∈ Del2 := Finset.mem_filter.mpr ⟨hd'_Del, fun hc => hnd1 (Finset.mem_filter.mpr ⟨hd'_Del, hc⟩)⟩
      have := Finset.min'_le S d' (Finset.mem_filter.mpr ⟨hd'_2, by omega⟩)
      omega
    obtain ⟨ht_half, _, hp_pos, hp_lt, _, hsbd⟩ :=
      hstrad_t2 (Finset.mem_filter.mp hz0_2).1 hd'_1 ha hc2 hcj hW_a hsum hd'_nA hd'_a hL_ne hR_ne
    set t := (fa d', (Finset.Icc (fm d') (fn d') ∩ A).card, fr d')
    set pLeft := ((Finset.Icc m n ∩ A).filter (· < d')).card
    set sNum := (type1Bound rows t).1
    set sDen := (type1Bound rows t).2
    set rc := uEffRow rows split sNum sDen
    have hchk_d1 : rc.ud * sDen ≤ 2 * (pLeft * rc.un * sDen + ((Finset.Icc m n ∩ A).card - pLeft) * sNum * rc.ud) := by
      unfold checkDepth1Only at hd1
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd1
      have hspec := hd1 t ht_half ((Finset.Icc m n ∩ A).card - 2) (by omega) (pLeft - 1) (by omega)
      simp only [show (Finset.Icc m n ∩ A).card - 2 + 2 = (Finset.Icc m n ∩ A).card by omega,
        show pLeft - 1 + 1 = pLeft by omega] at hspec
      exact hspec
    have hcontr : (rc.ud * sDen) * N < (rc.ud * sDen) * N := by
      calc (rc.ud * sDen) * N
          ≤ (2 * (pLeft * rc.un * sDen + ((Finset.Icc m n ∩ A).card - pLeft) * sNum * rc.ud)) * N :=
            Nat.mul_le_mul_right N hchk_d1
        _ = 2 * ((pLeft * rc.un * sDen + ((Finset.Icc m n ∩ A).card - pLeft) * sNum * rc.ud) * N) := by ring
        _ < 2 * (z0 * (rc.ud * sDen)) := Nat.mul_lt_mul_of_pos_left hsbd (by omega)
        _ = (2 * z0) * (rc.ud * sDen) := by ring
        _ ≤ N * (rc.ud * sDen) := Nat.mul_le_mul_right _ hz0_half
        _ = (rc.ud * sDen) * N := mul_comm _ _
    exact lt_irrefl _ hcontr
  -- Inject every `z ∈ Del2` into `type2List`.
  have hDel2_tuple : ∀ z ∈ Del2,
      ∃ d' m n, d' ∈ Del1 ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
        ((fa d', (Finset.Icc (fm d') (fn d') ∩ A).card, fr d'),
         (Finset.Icc m n ∩ A).card, ((Finset.Icc m n ∩ A).filter (· < d')).card) ∈ type2List rows split jMax ∧
        1 ≤ ((Finset.Icc m n ∩ A).filter (· < d')).card ∧
        ((Finset.Icc m n ∩ A).filter (· < d')).card < (Finset.Icc m n ∩ A).card ∧
        ((Finset.Icc m n ∩ A).filter (· > d')).card =
          (Finset.Icc m n ∩ A).card - ((Finset.Icc m n ∩ A).filter (· < d')).card := by
    intro z hz
    obtain ⟨a, m, n, d', ha, hc2, hcj, hW_a, hsum, hd'_Del, hd'_lt, hd'_nA, hd'_a, hL_ne, hR_ne⟩ :=
      hDel2_straddle z hz
    have hzDel := (Finset.mem_filter.mp hz).1
    have hd'_1 : d' ∈ Del1 := by
      by_contra hnd1
      have hd'_2 : d' ∈ Del2 := Finset.mem_filter.mpr ⟨hd'_Del, fun hc => hnd1 (Finset.mem_filter.mpr ⟨hd'_Del, hc⟩)⟩
      have hd'_half : 2 * d' ≤ N := by
        have hd'_hi := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hd'_a).2
        have hva := hlo a ha
        have hvda := (hall a (by omega)).2.1
        have hmul : 2 * d' * (rows.getD a defaultRow).vd ≤ N * (rows.getD a defaultRow).vd := by
          calc 2 * d' * (rows.getD a defaultRow).vd = 2 * (d' * (rows.getD a defaultRow).vd) := by ring
            _ ≤ 2 * ((rows.getD a defaultRow).vn * N) := Nat.mul_le_mul_left 2 hd'_hi
            _ = (2 * (rows.getD a defaultRow).vn) * N := by ring
            _ ≤ (rows.getD a defaultRow).vd * N := Nat.mul_le_mul_right N hva
            _ = N * (rows.getD a defaultRow).vd := mul_comm _ _
        exact Nat.le_of_mul_le_mul_right hmul hvda
      have := hno_del2_half d' hd'_2
      omega
    obtain ⟨_, ht2, hp_pos, hp_lt, hrc, _⟩ := hstrad_t2 hzDel hd'_1 ha hc2 hcj hW_a hsum hd'_nA hd'_a hL_ne hR_ne
    exact ⟨d', m, n, hd'_1, hsum, ht2, hp_pos, hp_lt, hrc⟩
  choose! gd gm gn hgd_1 hgd_sum hgd_t2 hgd_pp hgd_pl hgd_rc using hDel2_tuple
  have hDel2_inj : ∀ z₁ ∈ Del2, ∀ z₂ ∈ Del2,
      ((fa (gd z₁), (Finset.Icc (fm (gd z₁)) (fn (gd z₁)) ∩ A).card, fr (gd z₁)),
       (Finset.Icc (gm z₁) (gn z₁) ∩ A).card, ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card) =
      ((fa (gd z₂), (Finset.Icc (fm (gd z₂)) (fn (gd z₂)) ∩ A).card, fr (gd z₂)),
       (Finset.Icc (gm z₂) (gn z₂) ∩ A).card, ((Finset.Icc (gm z₂) (gn z₂) ∩ A).filter (· < gd z₂)).card) →
      z₁ = z₂ := by
    intro z₁ h1 z₂ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hteq, hkeq, hpeq⟩ := heq
    have hd_eq : gd z₁ = gd z₂ := hDel1_inj (gd z₁) (hgd_1 z₁ h1) (gd z₂) (hgd_1 z₂ h2)
      (by simp only [Prod.mk.injEq]; exact hteq)
    have hW := block_eq_of_cut (A := A) (cut := gd z₁)
      (k := (Finset.Icc (gm z₁) (gn z₁) ∩ A).card)
      (r := (Finset.Icc (gm z₁) (gn z₁) ∩ A).card - ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card)
      rfl hkeq.symm (hgd_rc z₁ h1)
      (by
        have h2rc := hgd_rc z₂ h2
        rw [← hd_eq, ← hkeq] at h2rc
        have hpeq' : ((Finset.Icc (gm z₂) (gn z₂) ∩ A).filter (· < gd z₁)).card =
                     ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card := by
          rw [hd_eq] at hpeq ⊢; exact hpeq.symm
        rw [hpeq'] at h2rc
        exact h2rc)
      (by have := hgd_pl z₁ h1; omega)
      (by have := hgd_pp z₁ h1; have := hgd_pl z₁ h1; omega)
    rw [← hgd_sum z₁ h1, ← hgd_sum z₂ h2, hW]
  have hDel2_card : Del2.card ≤ (type2List rows split jMax).length := by
    have hsub : Del2.image (fun z =>
        ((fa (gd z), (Finset.Icc (fm (gd z)) (fn (gd z)) ∩ A).card, fr (gd z)),
         (Finset.Icc (gm z) (gn z) ∩ A).card,
         ((Finset.Icc (gm z) (gn z) ∩ A).filter (· < gd z)).card)) ⊆
        (type2List rows split jMax).toFinset := by
      intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (hgd_t2 z hz)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hDel2_inj x hx y hy hxy)] at h1
    exact le_trans h1 (List.toFinset_card_le _)
  omega

/-! ## 6. Main Tight Finite Theorem -/

noncomputable def rowsDensity (rows : List Row) : ℝ :=
  ∑ i ∈ Finset.range rows.length,
    let r := rows.getD i defaultRow
    ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * ((r.k : ℝ) / r.p)

noncomputable def rowsRoundLoss (rows : List Row) (disc : List (ℕ × ℕ)) : ℝ :=
  ∑ i ∈ Finset.range rows.length,
    let r := rows.getD i defaultRow
    let b := disc.getD i (0, 0)
    ((b.1 : ℝ) + (b.2 : ℝ) + (r.k : ℝ)) / (r.p : ℝ)

theorem erdos867_tight {rows : List Row} {disc : List (ℕ × ℕ)} {split jMax : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true) (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
      rowsDensity rows * (N : ℝ) -
        (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) -
        rowsRoundLoss rows disc ≤ (A.card : ℝ) := by
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  set T := unionRows rows N
  set A := greedySet T
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hx)).1
  obtain ⟨hA_sub, hA_csf, _⟩ := greedySet_props hTpos
  refine ⟨A, hA_sub.trans (unionRows_subset_Icc hv N), hA_csf, ?_⟩
  have hdel := del_card_le hv hpure hplen hjp hd1 (N := N)
  have hcard_eq : (T \ A).card + A.card = T.card := by
    rw [Finset.card_sdiff_add_card_eq_card hA_sub]
  have hT_card : (T.card : ℝ) = ∑ i ∈ Finset.range rows.length, (((rows.getD i defaultRow).toFinset N).card : ℝ) := by
    exact_mod_cast unionRows_card_eq_sum hv N
  have hdisc_i : ∀ i ∈ Finset.range rows.length,
      let r := rows.getD i defaultRow
      let b := disc.getD i (0, 0)
      checkDisc r.bits r.p r.k b.1 b.2 = true := by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [List.all_eq_true] at hdisc
    have hz : (rows.getD i defaultRow, disc.getD i (0, 0)) ∈ List.zip rows disc := by
      rw [getD_eq_getElem' rows defaultRow hi, getD_eq_getElem' disc (0, 0) (by omega)]
      have hlenz : (List.zip rows disc).length = rows.length := by simp [hlen_d]
      have hmem := List.getElem_mem (l := List.zip rows disc) (n := i) (by omega)
      simpa [List.getElem_zip] using hmem
    exact hdisc _ hz
  have hsum_ge : rowsDensity rows * (N : ℝ) - rowsRoundLoss rows disc ≤ (T.card : ℝ) := by
    rw [hT_card]
    unfold rowsDensity rowsRoundLoss
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_range] at hi
    have hri := hall i hi
    exact Row.card_ge_real (hdisc_i i (Finset.mem_range.mpr hi)) hri.1 hri.2.1 hri.2.2.2.1 N
  have hdelR : ((T \ A).card : ℝ) ≤ (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) := by
    exact_mod_cast hdel
  have hcardR : ((T \ A).card : ℝ) + (A.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hcard_eq
  linarith

/-! ## 7. Upgrade A: Shared-Endpoint Floor Telescoping (`erdos867_tight_tele`) -/

noncomputable def rowsDiscLoss (rows : List Row) (disc : List (ℕ × ℕ)) : ℝ :=
  ∑ i ∈ Finset.range rows.length,
    let r := rows.getD i defaultRow
    let b := disc.getD i (0, 0)
    ((b.1 : ℝ) + (b.2 : ℝ)) / (r.p : ℝ)

noncomputable def rowsTeleFloorLoss (rows : List Row) : ℝ :=
  ∑ i ∈ Finset.range (rows.length - 1),
    let r := rows.getD i defaultRow
    let rn := rows.getD (i + 1) defaultRow
    max 0 ((r.k : ℝ) / (r.p : ℝ) - (rn.k : ℝ) / (rn.p : ℝ)) * (((r.vd : ℝ) - 1) / (r.vd : ℝ))

private lemma sum_tele_identity (d f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, d i * (f (i + 1) - f i) =
      d n * f n - d 0 * f 0 + ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem erdos867_tight_tele {rows : List Row} {disc : List (ℕ × ℕ)} {split jMax : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true) (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
      rowsDensity rows * (N : ℝ) -
        (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) -
        rowsDiscLoss rows disc -
        rowsTeleFloorLoss rows ≤ (A.card : ℝ) := by
  obtain ⟨_, hslt, _, hall, _, hlast, hchain, _, _⟩ := checkRowsValid_unpack hv
  set T := unionRows rows N
  set A := greedySet T
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hx)).1
  obtain ⟨hA_sub, hA_csf, _⟩ := greedySet_props hTpos
  refine ⟨A, hA_sub.trans (unionRows_subset_Icc hv N), hA_csf, ?_⟩
  have hdel := del_card_le hv hpure hplen hjp hd1 (N := N)
  have hcard_eq : (T \ A).card + A.card = T.card := Finset.card_sdiff_add_card_eq_card hA_sub
  have hT_card : (T.card : ℝ) = ∑ i ∈ Finset.range rows.length, (((rows.getD i defaultRow).toFinset N).card : ℝ) := by
    exact_mod_cast unionRows_card_eq_sum hv N
  have hdisc_i : ∀ i, i < rows.length →
      let r := rows.getD i defaultRow
      let b := disc.getD i (0, 0)
      checkDisc r.bits r.p r.k b.1 b.2 = true := by
    intro i hi
    simp only [List.all_eq_true] at hdisc
    have hz : (rows.getD i defaultRow, disc.getD i (0, 0)) ∈ List.zip rows disc := by
      rw [getD_eq_getElem' rows defaultRow hi, getD_eq_getElem' disc (0, 0) (by omega)]
      have hlenz : (List.zip rows disc).length = rows.length := by simp [hlen_d]
      have hmem := List.getElem_mem (l := List.zip rows disc) (n := i) (by omega)
      simpa [List.getElem_zip] using hmem
    exact hdisc _ hz
  set n := rows.length
  have hn_pos : 0 < n := by omega
  -- Shared endpoint fractional remainders: f_end 0 = frac(u_0 * N), f_end (i+1) = frac(v_i * N)
  let d : ℕ → ℝ := fun i => let r := rows.getD i defaultRow; (r.k : ℝ) / (r.p : ℝ)
  let f_end : ℕ → ℝ := fun k =>
    if k = 0 then
      let r := rows.getD 0 defaultRow
      ((r.un : ℝ) * N / r.ud) - ((r.un * N / r.ud : ℕ) : ℝ)
    else
      let r := rows.getD (k - 1) defaultRow
      ((r.vn : ℝ) * N / r.vd) - ((r.vn * N / r.vd : ℕ) : ℝ)
  -- Per-row lower bound keeping exact (hi_i - lo_i) endpoint difference!
  have hrow_exact : ∀ i ∈ Finset.range n,
      let r := rows.getD i defaultRow
      let b := disc.getD i (0, 0)
      ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * d i * N + d i * (f_end i - f_end (i + 1)) -
        ((b.1 : ℝ) + (b.2 : ℝ)) / (r.p : ℝ) ≤ ((r.toFinset N).card : ℝ) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    set r := rows.getD i defaultRow
    set b := disc.getD i (0, 0)
    have hri := hall i hi
    obtain ⟨hp, _, hbd⟩ := checkDisc_sound (hdisc_i i hi)
    set lo := r.un * N / r.ud
    set hi_n := r.vn * N / r.vd
    have hle : lo ≤ hi_n := by
      have hq1 : lo * r.ud ≤ r.un * N := Nat.div_mul_le_self _ _
      have hq2 : r.vn * N < (hi_n + 1) * r.vd := by
        have hq := Nat.div_add_mod (r.vn * N) r.vd
        have hm := Nat.mod_lt (r.vn * N) hri.2.1
        change r.vd * hi_n + r.vn * N % r.vd = r.vn * N at hq
        have : (hi_n + 1) * r.vd = r.vd * hi_n + r.vd := by ring
        have hm' : r.vn * N % r.vd < r.vd := hm
        linarith
      have hmul : lo * (r.ud * r.vd) < (hi_n + 1) * (r.ud * r.vd) := by
        have h1 : lo * r.ud * r.vd ≤ r.un * N * r.vd := Nat.mul_le_mul_right r.vd hq1
        have h2 : r.un * N * r.vd ≤ r.vn * N * r.ud := by
          calc r.un * N * r.vd = N * (r.un * r.vd) := by ring
            _ ≤ N * (r.vn * r.ud) := Nat.mul_le_mul_left N hri.2.2.2.1
            _ = r.vn * N * r.ud := by ring
        have h3 : r.vn * N * r.ud < (hi_n + 1) * r.vd * r.ud := Nat.mul_lt_mul_of_pos_right hq2 hri.1
        linarith
      have hlt' : lo < hi_n + 1 := Nat.lt_of_mul_lt_mul_right hmul
      exact Nat.lt_succ_iff.mp hlt'
    dsimp only
    rw [r.card_eq_sub hle]
    have hmono : prefMod r.bits r.p lo ≤ prefMod r.bits r.p hi_n := by
      rw [prefMod_eq_card, prefMod_eq_card]
      apply Finset.card_le_card
      intro x hx; simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
      exact ⟨⟨hx.1.1, le_trans hx.1.2 hle⟩, hx.2⟩
    rw [Nat.cast_sub hmono]
    have hpR : (0 : ℝ) < r.p := by exact_mod_cast hp
    have hhi_bd : ((r.k : ℝ) * hi_n - (b.1 : ℝ)) / r.p ≤ (prefMod r.bits r.p hi_n : ℝ) := by
      rw [div_le_iff₀ hpR]
      have : (r.k : ℝ) * hi_n ≤ (r.p : ℝ) * (prefMod r.bits r.p hi_n : ℝ) + (b.1 : ℝ) := by exact_mod_cast (hbd hi_n).1
      linarith
    have hlo_bd : (prefMod r.bits r.p lo : ℝ) ≤ ((r.k : ℝ) * lo + (b.2 : ℝ)) / r.p := by
      rw [le_div_iff₀ hpR]
      have : (r.p : ℝ) * (prefMod r.bits r.p lo : ℝ) ≤ (r.k : ℝ) * lo + (b.2 : ℝ) := by exact_mod_cast (hbd lo).2
      linarith
    have hf_next : f_end (i + 1) = ((r.vn : ℝ) * N / r.vd) - (hi_n : ℝ) := by
      simp [f_end, r, hi_n]
    have hf_cur : f_end i = ((r.un : ℝ) * N / r.ud) - (lo : ℝ) := by
      cases i with
      | zero => simp [f_end, r, lo]
      | succ j =>
        simp only [f_end, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hc := hchain j (by omega)
        set rp := rows.getD j defaultRow
        have hrp := hall j (by omega)
        have hratio : (rp.vn : ℝ) / rp.vd = (r.un : ℝ) / r.ud := by
          have hp1 : (0 : ℝ) < rp.vd := by exact_mod_cast hrp.2.1
          have hp2 : (0 : ℝ) < r.ud := by exact_mod_cast hri.1
          have hcR : (rp.vn : ℝ) * r.ud = (r.un : ℝ) * rp.vd := by exact_mod_cast hc
          field_simp; linarith
        have hnat_eq : rp.vn * N / rp.vd = r.un * N / r.ud := by
          have h1 : rp.vn * N * r.ud = r.un * N * rp.vd := by
            calc rp.vn * N * r.ud = N * (rp.vn * r.ud) := by ring
              _ = N * (r.un * rp.vd) := by rw [hc]
              _ = r.un * N * rp.vd := by ring
          have hpos1 := hrp.2.1
          have hpos2 := hri.1
          -- Both equal floor of same rational!
          apply Nat.le_antisymm
          · refine (Nat.le_div_iff_mul_le hpos2).mpr ?_
            have hq := Nat.div_mul_le_self (rp.vn * N) rp.vd
            have hm : (rp.vn * N / rp.vd) * rp.vd * r.ud ≤ rp.vn * N * r.ud := Nat.mul_le_mul_right r.ud hq
            have hm' : (rp.vn * N / rp.vd) * r.ud * rp.vd ≤ r.un * N * rp.vd := by linarith
            exact Nat.le_of_mul_le_mul_right hm' hpos1
          · refine (Nat.le_div_iff_mul_le hpos1).mpr ?_
            have hq := Nat.div_mul_le_self (r.un * N) r.ud
            have hm : (r.un * N / r.ud) * r.ud * rp.vd ≤ r.un * N * rp.vd := Nat.mul_le_mul_right rp.vd hq
            have hm' : (r.un * N / r.ud) * rp.vd * r.ud ≤ rp.vn * N * r.ud := by linarith
            exact Nat.le_of_mul_le_mul_right hm' hpos2
        rw [hnat_eq]
        change (rp.vn : ℝ) * N / rp.vd - (lo : ℝ) = (r.un : ℝ) * N / r.ud - (lo : ℝ)
        have h1 : (rp.vn : ℝ) * N / rp.vd = ((rp.vn : ℝ) / rp.vd) * N := by ring
        have h2 : (r.un : ℝ) * N / r.ud = ((r.un : ℝ) / r.ud) * N := by ring
        rw [h1, h2, hratio]
    have hdiff_eq : (hi_n : ℝ) - (lo : ℝ) = ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N + (f_end i - f_end (i + 1)) := by
      rw [hf_cur, hf_next]; ring
    have hsub_bd := sub_le_sub hhi_bd hlo_bd
    have hsimp : ((r.k : ℝ) * hi_n - (b.1 : ℝ)) / r.p - ((r.k : ℝ) * lo + (b.2 : ℝ)) / r.p =
        ((hi_n : ℝ) - (lo : ℝ)) * d i - ((b.1 : ℝ) + (b.2 : ℝ)) / r.p := by
      simp only [d]; field_simp; ring
    rw [hsimp, hdiff_eq] at hsub_bd
    linarith
  have hsum_ge : rowsDensity rows * (N : ℝ) - rowsDiscLoss rows disc +
      ∑ i ∈ Finset.range n, d i * (f_end i - f_end (i + 1)) ≤ (T.card : ℝ) := by
    rw [hT_card]
    unfold rowsDensity rowsDiscLoss
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have := hrow_exact i hi
    simp only [d] at this ⊢
    linarith
  -- Bound the telescoping sum from below!
  have hf0_nn : 0 ≤ f_end 0 := by
    simp only [f_end, ↓reduceIte]
    set r := rows.getD 0 defaultRow
    have hud : (0 : ℝ) < r.ud := by exact_mod_cast (hall 0 hn_pos).1
    have hmul : ((r.un * N / r.ud : ℕ) : ℝ) * r.ud ≤ (r.un : ℝ) * N := by exact_mod_cast Nat.div_mul_le_self (r.un * N) r.ud
    have : ((r.un * N / r.ud : ℕ) : ℝ) ≤ (r.un : ℝ) * N / r.ud := (le_div_iff₀ hud).mpr hmul
    linarith
  have hfn_zero : f_end n = 0 := by
    simp only [f_end, Nat.ne_of_gt hn_pos, ↓reduceIte]
    set r := rows.getD (n - 1) defaultRow
    have hvd : 0 < r.vd := (hall (n - 1) (by omega)).2.1
    rw [hlast, Nat.mul_div_cancel_left N hvd]
    have hvdR : (r.vd : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hvd
    field_simp; ring
  have hf_ub : ∀ i, i < n - 1 → 0 ≤ f_end (i + 1) ∧ f_end (i + 1) ≤ (((rows.getD i defaultRow).vd : ℝ) - 1) / ((rows.getD i defaultRow).vd : ℝ) := by
    intro i hi
    simp only [f_end, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set r := rows.getD i defaultRow
    have hvd : 0 < r.vd := (hall i (by omega)).2.1
    have hvdR : (0 : ℝ) < r.vd := by exact_mod_cast hvd
    have hdiv := Nat.div_add_mod (r.vn * N) r.vd
    have hmod := Nat.mod_lt (r.vn * N) hvd
    have hq_le : r.vn * N % r.vd ≤ r.vd - 1 := by omega
    have hdivR : (r.vn : ℝ) * N = (r.vd : ℝ) * ((r.vn * N / r.vd : ℕ) : ℝ) + ((r.vn * N % r.vd : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
    have hq_leR : ((r.vn * N % r.vd : ℕ) : ℝ) ≤ (r.vd : ℝ) - 1 := by
      have : ((r.vd - 1 : ℕ) : ℝ) = (r.vd : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← this]; exact_mod_cast hq_le
    constructor
    · rw [sub_nonneg, le_div_iff₀ hvdR]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hvdR]
      have hcancel : (((r.vd : ℝ) - 1) / (r.vd : ℝ)) * (r.vd : ℝ) = (r.vd : ℝ) - 1 := div_mul_cancel₀ _ (ne_of_gt hvdR)
      linarith
  have htele_eq : ∑ i ∈ Finset.range n, d i * (f_end i - f_end (i + 1)) =
      d 0 * f_end 0 - d n * f_end n - ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f_end (i + 1) := by
    have h := sum_tele_identity d f_end n
    have hneg : ∑ i ∈ Finset.range n, d i * (f_end i - f_end (i + 1)) =
        - ∑ i ∈ Finset.range n, d i * (f_end (i + 1) - f_end i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have htele_bd : ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f_end (i + 1) ≤ rowsTeleFloorLoss rows := by
    unfold rowsTeleFloorLoss
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, Finset.sum_range_succ, ← hn_eq]
    rw [hfn_zero, mul_zero, add_zero]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    obtain ⟨h0, h1⟩ := hf_ub i hi'
    have hmax : d i - d (i + 1) ≤ max 0 (d i - d (i + 1)) := le_max_right _ _
    calc (d i - d (i + 1)) * f_end (i + 1)
        ≤ max 0 (d i - d (i + 1)) * f_end (i + 1) := mul_le_mul_of_nonneg_right hmax h0
      _ ≤ max 0 (d i - d (i + 1)) * (((rows.getD i defaultRow).vd : ℝ) - 1) / ((rows.getD i defaultRow).vd : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 (le_max_left _ _)
      _ = max 0 (((rows.getD i defaultRow).k : ℝ) / ((rows.getD i defaultRow).p : ℝ) -
                 ((rows.getD (i + 1) defaultRow).k : ℝ) / ((rows.getD (i + 1) defaultRow).p : ℝ)) *
          ((((rows.getD i defaultRow).vd : ℝ) - 1) / ((rows.getD i defaultRow).vd : ℝ)) := by
          simp only [d]; ring
  have hd0_nn : 0 ≤ d 0 * f_end 0 := mul_nonneg (by positivity) hf0_nn
  have hdelR : ((T \ A).card : ℝ) ≤ (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) := by
    exact_mod_cast hdel
  have hcardR : ((T \ A).card : ℝ) + (A.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hcard_eq
  rw [htele_eq, hfn_zero, mul_zero, sub_zero] at hsum_ge
  linarith

end Erdos867Interval
