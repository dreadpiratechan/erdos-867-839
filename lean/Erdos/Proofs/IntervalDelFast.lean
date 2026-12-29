import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Erdos.Proofs.IntervalCert
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalCoverFast

/-!
# Pure-Lean `O(1)` Exact Deletion Checker (`IntervalDelFast.lean`) — Campaign V, Objective 6

Given a finite certified checkpoint `M` and small candidate lists `dHalf` (~3–8 elements)
and `dAll` (~30–65 elements), proves with ZERO `sorry`, ZERO `native_decide`, and ZERO `set_option`:
  `(unionRows rows M \ greedySet (unionRows rows M)).card ≤ dAll.length`

Combines directly with `IntervalCoverFast` (`O(log p)` `PrefTree`) to give a pure-Lean
checkpoint verifier closing **`N ≥ 42,618`**!
-/

namespace Erdos867DelFast

open Erdos867Interval Erdos867Cover Erdos867CoverFast

/-- Membership of `x` in `r.toFinset M` (pure `Init`). -/
def inRowAt (r : Row) (M x : Nat) : Bool :=
  decide (r.un * M / r.ud < x) && decide (x ≤ r.vn * M / r.vd) && r.bits.testBit (x % r.p)

/-- Membership of `x` in `unionRows rows M` (pure `Init`). -/
def inRowsAt (rows : List Row) (M x : Nat) : Bool :=
  rows.any (fun r => inRowAt r M x)

/-- Walk down from `x` to `lo + 1`, collecting up to `cnt` elements of `r.bits` not in `excl`
    in strictly **decreasing** order (closest to `x` first). -/
def takeLeftLoop (bits p lo : Nat) (excl : List Nat) : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | 0, _, _ => []
  | fuel + 1, x, cnt + 1 =>
    if x ≤ lo then []
    else if bits.testBit (x % p) && !(excl.contains x) then
      x :: takeLeftLoop bits p lo excl fuel (x - 1) cnt
    else
      takeLeftLoop bits p lo excl fuel (x - 1) (cnt + 1)

def takeLeftIn (r : Row) (M : Nat) (excl : List Nat) (x cnt : Nat) : List Nat :=
  let lo := r.un * M / r.ud
  if x ≤ lo then [] else takeLeftLoop r.bits r.p lo excl (x - lo) x cnt

/-- Walk up from `x` to `hi`, collecting up to `cnt` elements of `r.bits` not in `excl`
    in strictly **increasing** order (closest to `x` first). -/
def takeRightLoop (bits p hi : Nat) (excl : List Nat) : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | 0, _, _ => []
  | fuel + 1, x, cnt + 1 =>
    if hi < x then []
    else if bits.testBit (x % p) && !(excl.contains x) then
      x :: takeRightLoop bits p hi excl fuel (x + 1) cnt
    else
      takeRightLoop bits p hi excl fuel (x + 1) (cnt + 1)

def takeRightIn (r : Row) (M : Nat) (excl : List Nat) (x cnt : Nat) : List Nat :=
  let hi := r.vn * M / r.vd
  if hi < x then [] else takeRightLoop r.bits r.p hi excl (hi + 1 - x) x cnt

/-- Pure `Init` helper: sum of first `t` elements of `xs`. -/
def takeSum (xs : List Nat) (t : Nat) : Nat := (xs.take t).sum

/-- Check that every element of `xs` is strictly less than `z`. -/
def allLt (xs : List Nat) (z : Nat) : Bool := xs.all (fun x => decide (x < z))

/-- Check crossing sums at one cut `a < split - 1` (for `2 ≤ k ≤ jMax`, `1 ≤ r < k`).
    Requires `L.length == jMax - 1 && R.length == jMax - 1` so no block of size `≤ jMax`
    can jump across `row_{a+1}` into `row_{≥ a+2}`! -/
def checkCutSums (rows : List Row) (jMax M : Nat) (dHalf target : List Nat)
    (onlyHalf : Bool) (a : Nat) : Bool :=
  let ra := rows.getD a defaultRow
  let rb := rows.getD (a + 1) defaultRow
  let cut := ra.vn * M / ra.vd
  let L := takeLeftIn ra M dHalf cut (jMax - 1)
  let R := takeRightIn rb M dHalf (cut + 1) (jMax - 1)
  (L.length == jMax - 1) && (R.length == jMax - 1) &&
  (List.range (jMax - 1)).all fun dk =>
    let k := dk + 2
    (List.range (k - 1)).all fun dr =>
      let r := dr + 1
      let nl := k - r
      let s := takeSum L nl + takeSum R r
      if decide (s ≤ M) && (!onlyHalf || decide (2 * s ≤ M)) && inRowsAt rows M s then
        target.contains s
      else true

/-- Exact, unconditional check for the `1/2` boundary cut `a = split - 1` (handles BOTH even and odd `M`,
    with zero deletion assumptions on `(M/2, M]`!):
    When `ra.ud ≤ 4 * ra.un` (i.e. `u_{split-1} ≥ 1/4`), any crossing witness `W` satisfies `|W| = 2`,
    and if `x = max (ra ∩ [1, M/2] \ dHalf)` exists, then `W = {x, y}` for some `y ∈ (M/2, M - x] ∩ T`! -/
def checkMidCut (rows : List Row) (split M : Nat) (dHalf dAll : List Nat) : Bool :=
  let ra := rows.getD (split - 1) defaultRow
  decide (ra.ud ≤ 4 * ra.un) &&
  match takeLeftIn ra M dHalf (M / 2) 1 with
  | [] => true
  | x :: _ =>
    let cut := M / 2
    (List.range (M - x - cut)).all fun dy =>
      let y := cut + 1 + dy
      if inRowsAt rows M y && inRowsAt rows M (x + y) then dAll.contains (x + y) else true

/-- Does `d` appear as a crossing sum (with all terms `< d`) at some cut `a < split - 1`? -/
def isCrossWitness (rows : List Row) (split jMax M : Nat) (dHalf : List Nat) (d : Nat) : Bool :=
  (List.range (split - 1)).any fun a =>
    let ra := rows.getD a defaultRow
    let rb := rows.getD (a + 1) defaultRow
    let cut := ra.vn * M / ra.vd
    let L := takeLeftIn ra M dHalf cut (jMax - 1)
    let R := takeRightIn rb M dHalf (cut + 1) (jMax - 1)
    (List.range (jMax - 1)).any fun dk =>
      let k := dk + 2
      (List.range (k - 1)).any fun dr =>
        let r := dr + 1
        let nl := k - r
        decide (nl ≤ L.length) && decide (r ≤ R.length) &&
        decide (takeSum L nl + takeSum R r == d) &&
        allLt (L.take nl) d && allLt (R.take r) d

/-- Find emitter row index `< split` containing `d`. -/
def findEmitRow (rows : List Row) (split M d : Nat) : Option Nat :=
  (List.range split).find? (fun a => inRowAt (rows.getD a defaultRow) M d)

/-- Check all pure-row straddling sums around `d' ∈ dHalf`. -/
def checkDel2At (rows : List Row) (split jMax M : Nat) (dHalf dAll : List Nat) (d' : Nat) : Bool :=
  match findEmitRow rows split M d' with
  | none => false
  | some a =>
    let ra := rows.getD a defaultRow
    let L := takeLeftIn ra M dHalf (d' - 1) (jMax - 1)
    let R := takeRightIn ra M dHalf (d' + 1) (jMax - 1)
    (List.range (jMax - 1)).all fun dk =>
      let k := dk + 2
      (List.range (k - 1)).all fun dp =>
        let pL := dp + 1
        let pR := k - pL
        if pL ≤ L.length && pR ≤ R.length then
          let s := takeSum L pL + takeSum R pR
          if decide (s ≤ M) && inRowsAt rows M s then dAll.contains s else true
        else true

/-- **Complete pure-`Init` certificate check proving `|T \ A| ≤ dAll.length` at checkpoint `M`!** -/
def checkExactDelAt (rows : List Row) (split jMax M : Nat) (dHalf dAll : List Nat) : Bool :=
  dHalf.all (fun d => decide (2 * d ≤ M) && inRowsAt rows M d && isCrossWitness rows split jMax M dHalf d) &&
  (List.range (split - 1)).all (checkCutSums rows jMax M dHalf dHalf true) &&
  (List.range (split - 1)).all (checkCutSums rows jMax M dHalf dAll false) &&
  checkMidCut rows split M dHalf dAll &&
  dHalf.all (checkDel2At rows split jMax M dHalf dAll)

/-! ## Soundness Lemmas (Zero `sorry`, Zero `native_decide`, Zero `set_option`) -/

lemma inRowAt_iff {r : Row} {M x : Nat} :
    inRowAt r M x = true ↔ x ∈ r.toFinset M := by
  simp [inRowAt, Row.mem_toFinset, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

lemma inRowsAt_iff {rows : List Row} {M x : Nat} :
    inRowsAt rows M x = true ↔ x ∈ unionRows rows M := by
  simp only [inRowsAt, List.any_eq_true, unionRows, Finset.mem_biUnion, Finset.mem_range, inRowAt_iff]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, hi, by rwa [getD_eq_getElem' rows defaultRow hi]⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨rows.getD i defaultRow, getD_mem_of_lt rows defaultRow hi, hx⟩

lemma takeLeftLoop_spec (bits p lo : Nat) (excl : List Nat) :
    ∀ fuel x cnt, x - lo ≤ fuel →
      let L := takeLeftLoop bits p lo excl fuel x cnt
      L.Pairwise (· > ·) ∧
      L.length ≤ cnt ∧
      (∀ y ∈ L, lo < y ∧ y ≤ x ∧ bits.testBit (y % p) = true ∧ y ∉ excl) ∧
      (∀ z, lo < z → z ≤ x → bits.testBit (z % p) = true → z ∉ excl →
        (L.length < cnt → z ∈ L) ∧ (∀ w ∈ L, w < z → z ∈ L))
  | _, _, 0, _ => by simp [takeLeftLoop]
  | 0, x, _ + 1, hf => by
    simp only [takeLeftLoop, List.Pairwise.nil, List.length_nil, Nat.zero_le, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and]
    intro z h1 h2 _ _; omega
  | fuel + 1, x, cnt + 1, hf => by
    dsimp only [takeLeftLoop]
    split_ifs with hxle hhit
    · refine ⟨List.Pairwise.nil, Nat.zero_le _, by simp, fun z h1 h2 _ _ => by omega⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hhit
      obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeLeftLoop_spec bits p lo excl fuel (x - 1) cnt (by omega)
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := (hmem y hy).2.1; omega, hpw⟩,
              by simp; omega,
              fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨by omega, le_rfl, hhit.1, by simpa using hhit.2⟩
                · have := hmem y hy'; exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩,
              fun z hz1 hz2 hzb hzn => ?_⟩
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun _ => List.mem_cons_self, fun _ _ _ => List.mem_cons_self⟩
      · have hc := hcomp z hz1 (by omega) hzb hzn
        exact ⟨fun hlt => List.mem_cons_of_mem x (hc.1 (by simp at hlt; omega)),
               fun w hw hlt => by
                 rcases List.mem_cons.mp hw with rfl | hw'
                 · omega
                 · exact List.mem_cons_of_mem x (hc.2 w hw' hlt)⟩
    · obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeLeftLoop_spec bits p lo excl fuel (x - 1) (cnt + 1) (by omega)
      refine ⟨hpw, hlen,
              fun y hy => by have := hmem y hy; exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩,
              fun z hz1 hz2 hzb hzn => ?_⟩
      have hne : z ≠ x := fun hzx => by
        subst hzx
        exact hhit (by simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]; exact ⟨hzb, by simpa using hzn⟩)
      exact hcomp z hz1 (by omega) hzb hzn

lemma takeRightLoop_spec (bits p hi : Nat) (excl : List Nat) :
    ∀ fuel x cnt, hi + 1 - x ≤ fuel →
      let R := takeRightLoop bits p hi excl fuel x cnt
      R.Pairwise (· < ·) ∧
      R.length ≤ cnt ∧
      (∀ y ∈ R, x ≤ y ∧ y ≤ hi ∧ bits.testBit (y % p) = true ∧ y ∉ excl) ∧
      (∀ z, x ≤ z → z ≤ hi → bits.testBit (z % p) = true → z ∉ excl →
        (R.length < cnt → z ∈ R) ∧ (∀ w ∈ R, z < w → z ∈ R))
  | _, _, 0, _ => by simp [takeRightLoop]
  | 0, x, _ + 1, hf => by
    simp only [takeRightLoop, List.Pairwise.nil, List.length_nil, Nat.zero_le, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and]
    intro z h1 h2 _ _; omega
  | fuel + 1, x, cnt + 1, hf => by
    dsimp only [takeRightLoop]
    split_ifs with hgt hhit
    · refine ⟨List.Pairwise.nil, Nat.zero_le _, by simp, fun z h1 h2 _ _ => by omega⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hhit
      obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeRightLoop_spec bits p hi excl fuel (x + 1) cnt (by omega)
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := (hmem y hy).1; omega, hpw⟩,
              by simp; omega,
              fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨le_rfl, by omega, hhit.1, by simpa using hhit.2⟩
                · have := hmem y hy'; exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩,
              fun z hz1 hz2 hzb hzn => ?_⟩
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun _ => List.mem_cons_self, fun _ _ _ => List.mem_cons_self⟩
      · have hc := hcomp z (by omega) hz2 hzb hzn
        exact ⟨fun hlt => List.mem_cons_of_mem x (hc.1 (by simp at hlt; omega)),
               fun w hw hlt => by
                 rcases List.mem_cons.mp hw with rfl | hw'
                 · omega
                 · exact List.mem_cons_of_mem x (hc.2 w hw' hlt)⟩
    · obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeRightLoop_spec bits p hi excl fuel (x + 1) (cnt + 1) (by omega)
      refine ⟨hpw, hlen,
              fun y hy => by have := hmem y hy; exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩,
              fun z hz1 hz2 hzb hzn => ?_⟩
      have hne : z ≠ x := fun hzx => by
        subst hzx
        exact hhit (by simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]; exact ⟨hzb, by simpa using hzn⟩)
      exact hcomp z (by omega) hz2 hzb hzn

lemma takeLeftIn_spec (r : Row) (M : Nat) (excl : List Nat) {x : Nat} (cnt : Nat)
    (hxhi : x ≤ r.vn * M / r.vd) :
    let L := takeLeftIn r M excl x cnt
    L.Pairwise (· > ·) ∧
    L.length ≤ cnt ∧
    (∀ y ∈ L, y ∈ r.toFinset M ∧ y ≤ x ∧ y ∉ excl) ∧
    (∀ z ∈ r.toFinset M, z ≤ x → z ∉ excl →
      (L.length < cnt → z ∈ L) ∧ (∀ w ∈ L, w < z → z ∈ L)) := by
  dsimp only [takeLeftIn]
  split_ifs with hxle
  · refine ⟨List.Pairwise.nil, Nat.zero_le _, by simp, fun z hz _ _ => by
      have := (Row.mem_toFinset.mp hz).1; omega⟩
  · obtain ⟨hpw, hlen, hmem, hcomp⟩ :=
      takeLeftLoop_spec r.bits r.p (r.un * M / r.ud) excl (x - r.un * M / r.ud) x cnt le_rfl
    refine ⟨hpw, hlen,
            fun y hy => by
              have h := hmem y hy
              exact ⟨Row.mem_toFinset.mpr ⟨h.1, le_trans h.2.1 hxhi, h.2.2.1⟩, h.2.1, h.2.2.2⟩,
            fun z hz hzx hzn => by
              have h := Row.mem_toFinset.mp hz
              exact hcomp z h.1 hzx h.2.2 hzn⟩

lemma takeRightIn_spec (r : Row) (M : Nat) (excl : List Nat) {x : Nat} (cnt : Nat)
    (hxlo : r.un * M / r.ud < x) :
    let R := takeRightIn r M excl x cnt
    R.Pairwise (· < ·) ∧
    R.length ≤ cnt ∧
    (∀ y ∈ R, y ∈ r.toFinset M ∧ x ≤ y ∧ y ∉ excl) ∧
    (∀ z ∈ r.toFinset M, x ≤ z → z ∉ excl →
      (R.length < cnt → z ∈ R) ∧ (∀ w ∈ R, z < w → z ∈ R)) := by
  dsimp only [takeRightIn]
  split_ifs with hgt
  · refine ⟨List.Pairwise.nil, Nat.zero_le _, by simp, fun z hz _ _ => by
      have := (Row.mem_toFinset.mp hz).2.1; omega⟩
  · obtain ⟨hpw, hlen, hmem, hcomp⟩ :=
      takeRightLoop_spec r.bits r.p (r.vn * M / r.vd) excl (r.vn * M / r.vd + 1 - x) x cnt le_rfl
    refine ⟨hpw, hlen,
            fun y hy => by
              have h := hmem y hy
              exact ⟨Row.mem_toFinset.mpr ⟨lt_of_lt_of_le hxlo h.1, h.2.1, h.2.2.1⟩, h.1, h.2.2.2⟩,
            fun z hz hxz hzn => by
              have h := Row.mem_toFinset.mp hz
              exact hcomp z hxz h.2.1 h.2.2 hzn⟩

private lemma take_gt_eq_finset : ∀ (L : List Nat) (W : Finset Nat) (k : Nat),
    L.Pairwise (· > ·) →
    (∀ z ∈ W, z ∈ L) →
    (∀ w ∈ W, ∀ y ∈ L, w < y → y ∈ W) →
    W.card = k →
    k ≤ L.length ∧ (L.take k).toFinset = W ∧ ∑ w ∈ W, w = (L.take k).sum
  | [], W, k, _, hzin, _, hcard => by
    have : W = ∅ := Finset.eq_empty_of_forall_notMem (fun z hz => by simpa using hzin z hz)
    subst this; simp at hcard; subst hcard; simp
  | a :: as, W, k, hpw, hzin, hup, hcard => by
    cases k with
    | zero =>
      have : W = ∅ := Finset.card_eq_zero.mp hcard
      subst this; simp
    | succ k' =>
      simp only [List.pairwise_cons] at hpw
      have hne : W.Nonempty := Finset.card_pos.mp (by omega)
      have ha_in : a ∈ W := by
        obtain ⟨w, hw⟩ := hne
        rcases List.mem_cons.mp (hzin w hw) with rfl | hwas
        · exact hw
        · exact hup w hw a List.mem_cons_self (hpw.1 w hwas)
      set W' := W.erase a
      have hW'_sub : ∀ z ∈ W', z ∈ as := fun z hz => by
        obtain ⟨hne', hzw⟩ := Finset.mem_erase.mp hz
        exact (List.mem_cons.mp (hzin z hzw)).resolve_left hne'
      have hW'_up : ∀ w ∈ W', ∀ y ∈ as, w < y → y ∈ W' := fun w hw y hy hlt => by
        have hya : y ≠ a := fun h => by have := hpw.1 y hy; omega
        exact Finset.mem_erase.mpr ⟨hya, hup w (Finset.mem_of_mem_erase hw) y (List.mem_cons_of_mem a hy) hlt⟩
      have hW'_card : W'.card = k' := by rw [Finset.card_erase_of_mem ha_in, hcard]; omega
      obtain ⟨hkl, hfeq, hsum⟩ := take_gt_eq_finset as W' k' hpw.2 hW'_sub hW'_up hW'_card
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.take_succ_cons, List.toFinset_cons, hfeq]; exact Finset.insert_erase ha_in
      · rw [List.take_succ_cons, List.sum_cons, ← hsum, Finset.add_sum_erase W (fun x => x) ha_in]

private lemma take_lt_eq_finset : ∀ (R : List Nat) (W : Finset Nat) (k : Nat),
    R.Pairwise (· < ·) →
    (∀ z ∈ W, z ∈ R) →
    (∀ w ∈ W, ∀ y ∈ R, y < w → y ∈ W) →
    W.card = k →
    k ≤ R.length ∧ (R.take k).toFinset = W ∧ ∑ w ∈ W, w = (R.take k).sum
  | [], W, k, _, hzin, _, hcard => by
    have : W = ∅ := Finset.eq_empty_of_forall_notMem (fun z hz => by simpa using hzin z hz)
    subst this; simp at hcard; subst hcard; simp
  | a :: as, W, k, hpw, hzin, hdn, hcard => by
    cases k with
    | zero =>
      have : W = ∅ := Finset.card_eq_zero.mp hcard
      subst this; simp
    | succ k' =>
      simp only [List.pairwise_cons] at hpw
      have hne : W.Nonempty := Finset.card_pos.mp (by omega)
      have ha_in : a ∈ W := by
        obtain ⟨w, hw⟩ := hne
        rcases List.mem_cons.mp (hzin w hw) with rfl | hwas
        · exact hw
        · exact hdn w hw a List.mem_cons_self (hpw.1 w hwas)
      set W' := W.erase a
      have hW'_sub : ∀ z ∈ W', z ∈ as := fun z hz => by
        obtain ⟨hne', hzw⟩ := Finset.mem_erase.mp hz
        exact (List.mem_cons.mp (hzin z hzw)).resolve_left hne'
      have hW'_dn : ∀ w ∈ W', ∀ y ∈ as, y < w → y ∈ W' := fun w hw y hy hlt => by
        have hya : y ≠ a := fun h => by have := hpw.1 y hy; omega
        exact Finset.mem_erase.mpr ⟨hya, hdn w (Finset.mem_of_mem_erase hw) y (List.mem_cons_of_mem a hy) hlt⟩
      have hW'_card : W'.card = k' := by rw [Finset.card_erase_of_mem ha_in, hcard]; omega
      obtain ⟨hkl, hfeq, hsum⟩ := take_lt_eq_finset as W' k' hpw.2 hW'_sub hW'_dn hW'_card
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [List.take_succ_cons, List.toFinset_cons, hfeq]; exact Finset.insert_erase ha_in
      · rw [List.take_succ_cons, List.sum_cons, ← hsum, Finset.add_sum_erase W (fun x => x) ha_in]

private lemma left_subset_take_eq {r : Row} {M x cnt k : Nat} {excl : List Nat} {W : Finset Nat}
    (hxhi : x ≤ r.vn * M / r.vd) (hkle : k ≤ cnt)
    (hW_sub : ∀ z ∈ W, z ∈ r.toFinset M ∧ z ≤ x ∧ z ∉ excl)
    (hW_up : ∀ w ∈ W, ∀ y ∈ r.toFinset M, w < y → y ≤ x → y ∉ excl → y ∈ W)
    (hcard : W.card = k) :
    let L := takeLeftIn r M excl x cnt
    k ≤ L.length ∧ (L.take k).toFinset = W ∧ ∑ w ∈ W, w = (L.take k).sum := by
  obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeLeftIn_spec r M excl cnt hxhi
  set L := takeLeftIn r M excl x cnt
  have hL_up : ∀ w ∈ W, ∀ y ∈ L, w < y → y ∈ W := fun w hw y hy hlt =>
    hW_up w hw y (hmem y hy).1 hlt (hmem y hy).2.1 (hmem y hy).2.2
  have hW_in_L : ∀ z ∈ W, z ∈ L := by
    intro z hz
    have hzd := hW_sub z hz
    by_cases hfull : L.length < cnt
    · exact (hcomp z hzd.1 hzd.2.1 hzd.2.2).1 hfull
    · by_contra hnot
      have hall_gt : ∀ y ∈ L, z < y := fun y hy => by
        by_contra hle
        have hlt : y < z := by have : y ≠ z := fun h => hnot (h ▸ hy); omega
        exact hnot ((hcomp z hzd.1 hzd.2.1 hzd.2.2).2 y hy hlt)
      have hnd : L.Nodup := hpw.imp (by omega)
      have h1 : L.length ≤ (W.erase z).card := by
        have hsub' : L.toFinset ⊆ W.erase z := fun y hy =>
          Finset.mem_erase.mpr ⟨by have := hall_gt y (List.mem_toFinset.mp hy); omega,
            hL_up z hz y (List.mem_toFinset.mp hy) (hall_gt y (List.mem_toFinset.mp hy))⟩
        calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (W.erase z).card := Finset.card_le_card hsub'
      have hpos_k : 0 < k := hcard ▸ Finset.card_pos.mpr ⟨z, hz⟩
      rw [Finset.card_erase_of_mem hz, hcard] at h1; omega
  exact take_gt_eq_finset L W k hpw hW_in_L hL_up hcard

private lemma right_subset_take_eq {r : Row} {M x cnt k : Nat} {excl : List Nat} {W : Finset Nat}
    (hxlo : r.un * M / r.ud < x) (hkle : k ≤ cnt)
    (hW_sub : ∀ z ∈ W, z ∈ r.toFinset M ∧ x ≤ z ∧ z ∉ excl)
    (hW_dn : ∀ w ∈ W, ∀ y ∈ r.toFinset M, x ≤ y → y < w → y ∉ excl → y ∈ W)
    (hcard : W.card = k) :
    let R := takeRightIn r M excl x cnt
    k ≤ R.length ∧ (R.take k).toFinset = W ∧ ∑ w ∈ W, w = (R.take k).sum := by
  obtain ⟨hpw, hlen, hmem, hcomp⟩ := takeRightIn_spec r M excl cnt hxlo
  set R := takeRightIn r M excl x cnt
  have hR_dn : ∀ w ∈ W, ∀ y ∈ R, y < w → y ∈ W := fun w hw y hy hlt =>
    hW_dn w hw y (hmem y hy).1 (hmem y hy).2.1 hlt (hmem y hy).2.2
  have hW_in_R : ∀ z ∈ W, z ∈ R := by
    intro z hz
    have hzd := hW_sub z hz
    by_cases hfull : R.length < cnt
    · exact (hcomp z hzd.1 hzd.2.1 hzd.2.2).1 hfull
    · by_contra hnot
      have hall_lt : ∀ y ∈ R, y < z := fun y hy => by
        by_contra hle
        have hlt : z < y := by have : y ≠ z := fun h => hnot (h ▸ hy); omega
        exact hnot ((hcomp z hzd.1 hzd.2.1 hzd.2.2).2 y hy hlt)
      have hnd : R.Nodup := hpw.imp (by omega)
      have h1 : R.length ≤ (W.erase z).card := by
        have hsub' : R.toFinset ⊆ W.erase z := fun y hy =>
          Finset.mem_erase.mpr ⟨by have := hall_lt y (List.mem_toFinset.mp hy); omega,
            hR_dn z hz y (List.mem_toFinset.mp hy) (hall_lt y (List.mem_toFinset.mp hy))⟩
        calc R.length = R.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (W.erase z).card := Finset.card_le_card hsub'
      have hpos_k : 0 < k := hcard ▸ Finset.card_pos.mpr ⟨z, hz⟩
      rw [Finset.card_erase_of_mem hz, hcard] at h1; omega
  exact take_lt_eq_finset R W k hpw hW_in_R hR_dn hcard

/-- Exact equality `cut_a = lo_{a+1}` from `checkRowsValid`. -/
private lemma cut_succ_eq_lo {rows : List Row} {split jMax M a : Nat}
    (hv : checkRowsValid rows split jMax = true) (ha : a + 1 < rows.length) :
    (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud =
    (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd := by
  obtain ⟨_, _, _, hall, _, _, hchain, _, _⟩ := checkRowsValid_unpack hv
  have hc := hchain a ha
  have h1 := (hall a (by omega)).2.1
  have h2 := (hall (a + 1) ha).1
  have hm : (rows.getD a defaultRow).vn * M * (rows.getD (a + 1) defaultRow).ud =
      (rows.getD (a + 1) defaultRow).un * M * (rows.getD a defaultRow).vd := by
    calc _ = M * ((rows.getD a defaultRow).vn * (rows.getD (a + 1) defaultRow).ud) := by ring
      _ = M * ((rows.getD (a + 1) defaultRow).un * (rows.getD a defaultRow).vd) := by rw [hc]
      _ = _ := by ring
  apply Nat.le_antisymm
  · refine (Nat.le_div_iff_mul_le h1).mpr ?_
    have hq := Nat.div_mul_le_self ((rows.getD (a + 1) defaultRow).un * M) (rows.getD (a + 1) defaultRow).ud
    exact Nat.le_of_mul_le_mul_right (by linarith [Nat.mul_le_mul_right (rows.getD a defaultRow).vd hq]) h2
  · refine (Nat.le_div_iff_mul_le h2).mpr ?_
    have hq := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * M) (rows.getD a defaultRow).vd
    exact Nat.le_of_mul_le_mul_right (by linarith [Nat.mul_le_mul_right (rows.getD (a + 1) defaultRow).ud hq]) h1

/-- Exact inequality `lo_{a+1} < cut_a + 1` from `checkRowsValid`. -/
private lemma cut_succ_gt_lo {rows : List Row} {split jMax M a : Nat}
    (hv : checkRowsValid rows split jMax = true) (ha : a + 1 < rows.length) :
    (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud <
    (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd + 1 := by
  rw [cut_succ_eq_lo hv ha]; omega

/-- No crossing block `W = Icc m n ∩ A` of size `≤ jMax` with `W.min' ∈ row_a` and an element
    `> cut_a` can jump across `row_{a+1}` into `row_{≥ a+2}` when `takeRightIn row_{a+1}` has
    length `jMax - 1` (and all its elements are `< max' W` and in `A`)! -/
private lemma cross_in_adj_rows {rows : List Row} {split jMax M a m n : Nat}
    {A : Finset Nat} {excl : List Nat}
    (hv : checkRowsValid rows split jMax = true) (ha : a + 1 < rows.length)
    (hW_card : (Finset.Icc m n ∩ A).card ≤ jMax)
    (hW_ne : (Finset.Icc m n ∩ A).Nonempty)
    (hw0_a : (Finset.Icc m n ∩ A).min' hW_ne ∈ (rows.getD a defaultRow).toFinset M)
    (hA_sub : A ⊆ unionRows rows M)
    (hR_len : (takeRightIn (rows.getD (a + 1) defaultRow) M excl
        ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd + 1) (jMax - 1)).length = jMax - 1)
    (hR_in_A : ∀ y ∈ takeRightIn (rows.getD (a + 1) defaultRow) M excl
        ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd + 1) (jMax - 1), y ∈ A) :
    ∀ w ∈ Finset.Icc m n ∩ A,
      w ∈ (rows.getD a defaultRow).toFinset M ∨ w ∈ (rows.getD (a + 1) defaultRow).toFinset M := by
  set W := Finset.Icc m n ∩ A
  set cut := (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd
  set R := takeRightIn (rows.getD (a + 1) defaultRow) M excl (cut + 1) (jMax - 1)
  have hR_spec := takeRightIn_spec (rows.getD (a + 1) defaultRow) M excl (jMax - 1) (cut_succ_gt_lo hv ha)
  intro w hw
  obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hw).2)
  have hab : a ≤ b := by
    by_contra hlt; push_neg at hlt
    exact (not_lt_of_ge (Finset.min'_le W w hw)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
  by_cases hle : b ≤ a + 1
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr hwb
    · have hba : b = a := by omega
      exact Or.inl (hba ▸ hwb)
  · exfalso
    have hgt : a + 1 < b := by omega
    have hR_sub_W : R.toFinset ⊆ (W.erase (W.min' hW_ne)).erase w := by
      intro y hy
      have hyR := List.mem_toFinset.mp hy
      have hy_row := (hR_spec.2.2.1 y hyR).1
      have h1 : W.min' hW_ne < y := elem_lt_elem_of_row_lt hv (by omega : a < a + 1) ha hw0_a hy_row
      have h2 : y < w := elem_lt_elem_of_row_lt hv hgt hb_lt hy_row hwb
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem W hW_ne)).1).1
      have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hw).1).2
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hR_in_A y hyR⟩⟩⟩
    have hnd : R.Nodup := hR_spec.1.imp (by omega)
    have hcard_R : R.length ≤ (W.erase (W.min' hW_ne) |>.erase w).card := by
      calc R.length = R.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ _ := Finset.card_le_card hR_sub_W
    have hmin_lt_w : W.min' hW_ne < w := elem_lt_elem_of_row_lt hv (by omega : a < b) hb_lt hw0_a hwb
    have hw_in_er : w ∈ W.erase (W.min' hW_ne) := Finset.mem_erase.mpr ⟨by omega, hw⟩
    rw [Finset.card_erase_of_mem hw_in_er, Finset.card_erase_of_mem (Finset.min'_mem W hW_ne), hR_len] at hcard_R
    have := Finset.card_pos.mpr hW_ne
    have hge2 : 2 ≤ W.card := by
      have : ({W.min' hW_ne, w} : Finset Nat) ⊆ W := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Finset.min'_mem W hW_ne; exact hw]
      calc 2 = ({W.min' hW_ne, w} : Finset Nat).card := by rw [Finset.card_pair (by omega)]
        _ ≤ W.card := Finset.card_le_card this
    omega

/-- **Reusable `no_del2_half` lemma:** under `checkDepth1Only`, NO element `z ∈ T \ A` with `2*z ≤ M`
    can lack a cross-boundary witness! -/
private lemma exists_cross_of_del_half {rows : List Row} {split jMax M : Nat}
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hd1 : checkDepth1Only rows split jMax = true) :
    ∀ z ∈ unionRows rows M \ greedySet (unionRows rows M), 2 * z ≤ M →
      ∃ a m n, a + 1 < split ∧ 2 ≤ (Finset.Icc m n ∩ greedySet (unionRows rows M)).card ∧
        (Finset.Icc m n ∩ greedySet (unionRows rows M)).card ≤ jMax ∧
        (∀ w ∈ Finset.Icc m n ∩ greedySet (unionRows rows M), w < z) ∧
        ∑ w ∈ Finset.Icc m n ∩ greedySet (unionRows rows M), w = z ∧
        (∀ hne : (Finset.Icc m n ∩ greedySet (unionRows rows M)).Nonempty,
          (Finset.Icc m n ∩ greedySet (unionRows rows M)).min' hne ∈ (rows.getD a defaultRow).toFinset M) ∧
        ∃ w ∈ Finset.Icc m n ∩ greedySet (unionRows rows M), (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd < w := by
  classical
  obtain ⟨_, hslt, _, hall, _, _, _, hlo, hhi⟩ := checkRowsValid_unpack hv
  set T := unionRows rows M
  set A := greedySet T
  set Del := T \ A
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv M hx)).1
  obtain ⟨hA_sub, _, hdel_wit⟩ := greedySet_props hTpos
  -- Exact mirror of `hno_del2_half` inside `IntervalCSF.lean`, yielding `a + 1 < split` since `2 * z ≤ M`!
  have hrow_of_wit : ∀ z ∈ Del,
      ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
        (Finset.Icc m n ∩ A).card ≤ jMax ∧
        (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
        (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
          (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset M) := by
    intro z hz
    obtain ⟨m, n, hc2, hltz, hsum⟩ := hdel_wit z hz
    set W := Finset.Icc m n ∩ A
    have hWsubT : W ⊆ T := Finset.inter_subset_right.trans hA_sub
    have hzM : z ≤ M := (Finset.mem_Icc.mp (unionRows_subset_Icc hv M (Finset.mem_sdiff.mp hz).1)).2
    have hcj : W.card ≤ jMax := card_le_jMax_of_sum_le hv hWsubT (by omega)
    have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ⟨ha_lt, hw0_row⟩, _⟩ := unique_row_of_mem hv (hWsubT (Finset.min'_mem W hne))
    have ha_sp : a < split := by
      by_contra hge; push_neg at hge
      have hbd := (row_strict_bounds (hall a ha_lt).1 (hall a ha_lt).2.1 hw0_row).1
      have hha := hhi a hge ha_lt
      have hw0_half : M < 2 * W.min' hne := by
        have h1 : M * (rows.getD a defaultRow).ud ≤ 2 * (rows.getD a defaultRow).un * M := by
          calc M * (rows.getD a defaultRow).ud = (rows.getD a defaultRow).ud * M := mul_comm _ _
            _ ≤ (2 * (rows.getD a defaultRow).un) * M := Nat.mul_le_mul_right M hha
        exact Nat.lt_of_mul_lt_mul_right (by linarith [Nat.mul_lt_mul_of_pos_left hbd (by omega : 0 < 2)])
      have hsum_ge : 2 * W.min' hne ≤ ∑ w ∈ W, w := by
        have := Finset.card_nsmul_le_sum W id (W.min' hne) (fun w hw => Finset.min'_le W w hw)
        simp only [smul_eq_mul, id_eq] at this; exact le_trans (Nat.mul_le_mul_right _ hc2) this
      omega
    exact ⟨a, m, n, ha_sp, hc2, hcj, hltz, hsum, fun _ => hw0_row⟩
  have hgt_cut_of_row_gt : ∀ {a b w : ℕ}, a < b → b < rows.length →
      w ∈ (rows.getD b defaultRow).toFinset M →
      (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd < w := by
    intro a b w hab hb hw
    have h1 := (row_strict_bounds (hall b hb).1 (hall b hb).2.1 hw).1
    have h2 := chain_le hv a b hab hb
    have hcut := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * M) (rows.getD a defaultRow).vd
    have hvda := (hall a (by omega)).2.1
    have hudb := (hall b hb).1
    have hmul : ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd) *
        ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) <
        w * ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) := by
      calc _ = ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * (rows.getD a defaultRow).vd) *
                (rows.getD b defaultRow).ud := by ring
        _ ≤ ((rows.getD a defaultRow).vn * M) * (rows.getD b defaultRow).ud := Nat.mul_le_mul_right _ hcut
        _ = ((rows.getD a defaultRow).vn * (rows.getD b defaultRow).ud) * M := by ring
        _ ≤ ((rows.getD b defaultRow).un * (rows.getD a defaultRow).vd) * M := Nat.mul_le_mul_right _ h2
        _ = ((rows.getD b defaultRow).un * M) * (rows.getD a defaultRow).vd := by ring
        _ < (w * (rows.getD b defaultRow).ud) * (rows.getD a defaultRow).vd := Nat.mul_lt_mul_of_pos_right h1 hvda
        _ = w * ((rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let hasCross (z : ℕ) : Prop :=
    ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
      (Finset.Icc m n ∩ A).card ≤ jMax ∧
      (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
      ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
      (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
        (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset M) ∧
      ∃ w ∈ Finset.Icc m n ∩ A, (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd < w
  let Del2 := Del.filter (fun z => ¬ hasCross z)
  have hno_del2_half : ∀ z ∈ Del2, M < 2 * z := by
    by_contra h; push_neg at h
    set S := Del2.filter (fun z => 2 * z ≤ M)
    have hSne : S.Nonempty := by obtain ⟨z, hz, hle⟩ := h; exact ⟨z, Finset.mem_filter.mpr ⟨hz, hle⟩⟩
    set z0 := S.min' hSne
    obtain ⟨hz0_2, hz0_half⟩ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    obtain ⟨hz0_Del, hnc⟩ := Finset.mem_filter.mp hz0_2
    obtain ⟨a, m, n, ha, hc2, hcj, hltz0, hsum, hw0_fn⟩ := hrow_of_wit z0 hz0_Del
    set W := Finset.Icc m n ∩ A
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    have hw0_a := hw0_fn hW_ne
    have hW_a : W ⊆ (rows.getD a defaultRow).toFinset M := by
      intro w hw
      by_cases hgt : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd < w
      · exact (hnc ⟨a, m, n, ha, hc2, hcj, hltz0, hsum, hw0_fn, w, hw, hgt⟩).elim
      · obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hw).2)
        have hab : a ≤ b := by
          by_contra hlt; push_neg at hlt
          exact (not_lt_of_ge (Finset.min'_le W w hw)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
        have hba : b ≤ a := by
          by_contra hgt'; push_neg at hgt'; exact hgt (hgt_cut_of_row_gt hgt' hb_lt hwb)
        have hbeq : b = a := by omega
        exact hbeq ▸ hwb
    have hnot_pure : ¬ (∀ x ∈ (rows.getD a defaultRow).toFinset M,
        ∀ p ∈ W, ∀ q ∈ W, p ≤ x → x ≤ q → x ∈ W) := fun hp =>
      checkPureRows_sound hv hpure hplen hjp ha hW_a hp hc2 hcj hsum (Finset.mem_sdiff.mp hz0_Del).1
    push_neg at hnot_pure
    obtain ⟨d', hd'_a, p, hpW, q, hqW, hpd, hdq, hd'_nW⟩ := hnot_pure
    have hpd_lt : p < d' := by by_contra hle; exact hd'_nW (by rwa [show d' = p by omega])
    have hdq_lt : d' < q := by by_contra hle; exact hd'_nW (by rwa [show d' = q by omega])
    have hd'_nA : d' ∉ A := fun hdA => hd'_nW (Finset.mem_inter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hpW).1).1; omega,
                           by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hqW).1).2; omega⟩, hdA⟩)
    have hd'_Del : d' ∈ Del := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hd'_a⟩, hd'_nA⟩
    have hd'_ltz0 : d' < z0 := lt_trans hdq_lt (hltz0 q hqW)
    have hd'_cross : hasCross d' := by
      by_contra hnc'
      have := Finset.min'_le S d' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd'_Del, hnc'⟩, by omega⟩)
      omega
    -- Extract crossing lower bound `sNum * M < d' * sDen` for `d'`.
    obtain ⟨ad, md, nd, had, hcd2, hcdj, _, hsd, hwd0_fn, wHi, hwHi_W, hwHi_gt⟩ := hd'_cross
    set Wd := Finset.Icc md nd ∩ A
    set cutd := (rows.getD ad defaultRow).vn * M / (rows.getD ad defaultRow).vd
    set rd := (Wd.filter (· > cutd)).card
    have hWd_ne : Wd.Nonempty := Finset.card_pos.mp (by omega)
    have hwd0_a := hwd0_fn hWd_ne
    have hRd_ne : (Wd.filter (· > cutd)).Nonempty := ⟨wHi, Finset.mem_filter.mpr ⟨hwHi_W, hwHi_gt⟩⟩
    have hLd_ne : (Wd.filter (fun w => ¬ w > cutd)).Nonempty :=
      ⟨Wd.min' hWd_ne, Finset.mem_filter.mpr ⟨Finset.min'_mem Wd hWd_ne, by
        have := (Row.mem_toFinset.mp hwd0_a).2.1; omega⟩⟩
    have hrd_pos : 1 ≤ rd := Finset.card_pos.mpr hRd_ne
    have hsum_d : (Wd.filter (fun w => ¬ w > cutd)).card + rd = Wd.card := by
      have := Finset.card_filter_add_card_filter_not (s := Wd) (p := fun w => w > cutd)
      omega
    have hrd_lt : rd < Wd.card := by have := Finset.card_pos.mpr hLd_ne; omega
    have hbd_d : ((Wd.card - rd) * (rows.getD ad defaultRow).un * (rows.getD (ad + 1) defaultRow).ud +
        rd * (rows.getD (ad + 1) defaultRow).un * (rows.getD ad defaultRow).ud) * M <
        d' * ((rows.getD ad defaultRow).ud * (rows.getD (ad + 1) defaultRow).ud) := by
      have hReq : Wd.filter (fun w => ¬¬ w > cutd) = Wd.filter (· > cutd) := by ext w; simp
      refine sum_split_lt_mul (P := (fun w => ¬ w > cutd)) hLd_ne (by rwa [hReq])
        (by omega) (show (Wd.filter (fun w => ¬¬ w > cutd)).card = rd by rw [hReq]) hsd ?_ ?_ (hall ad (by omega)).1 (hall (ad + 1) (by omega)).1
      · intro w hw
        obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
        obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hwW).2)
        have hab : ad ≤ b := by
          by_contra hlt; push_neg at hlt
          exact (not_lt_of_ge (Finset.min'_le Wd w hwW)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hwd0_a)
        have hba : b ≤ ad := by
          by_contra hgt'; push_neg at hgt'; exact hwle (hgt_cut_of_row_gt hgt' hb_lt hwb)
        have hbeq : b = ad := by omega
        exact (row_strict_bounds (hall ad (by omega)).1 (hall ad (by omega)).2.1 (hbeq ▸ hwb)).1
      · intro w hw; rw [hReq] at hw
        obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
        obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hwW).2)
        have hab : ad + 1 ≤ b := by
          by_contra hle; push_neg at hle
          rcases Nat.eq_or_lt_of_le (show b ≤ ad by omega) with hbeq | hlt
          · have := (Row.mem_toFinset.mp (hbeq ▸ hwb)).2.1; omega
          · have := elem_lt_elem_of_row_lt hv hlt (by omega) hwb hwd0_a
            have := Finset.min'_le Wd w hwW; omega
        have hu := chain_u_le hv hab hb_lt
        have hws := (row_strict_bounds (hall b hb_lt).1 (hall b hb_lt).2.1 hwb).1
        have hmul : (rows.getD (ad + 1) defaultRow).un * M * (rows.getD b defaultRow).ud <
            w * (rows.getD (ad + 1) defaultRow).ud * (rows.getD b defaultRow).ud := by
          calc _ = ((rows.getD (ad + 1) defaultRow).un * (rows.getD b defaultRow).ud) * M := by ring
            _ ≤ ((rows.getD b defaultRow).un * (rows.getD (ad + 1) defaultRow).ud) * M := Nat.mul_le_mul_right _ hu
            _ = ((rows.getD b defaultRow).un * M) * (rows.getD (ad + 1) defaultRow).ud := by ring
            _ < (w * (rows.getD b defaultRow).ud) * (rows.getD (ad + 1) defaultRow).ud :=
                Nat.mul_lt_mul_of_pos_right hws (hall (ad + 1) (by omega)).1
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
    set td := (ad, Wd.card, rd)
    set sNum := (type1Bound rows td).1
    set sDen := (type1Bound rows td).2
    have hMpos : 0 < M := by
      have := (Finset.mem_Icc.mp (unionRows_subset_Icc hv M (Finset.mem_sdiff.mp hz0_Del).1)).1; omega
    have hlt_half : 2 * sNum < sDen := by
      have : 2 * sNum * M < sDen * M := by
        calc 2 * sNum * M = 2 * (sNum * M) := by ring
          _ < 2 * (d' * sDen) := Nat.mul_lt_mul_of_pos_left hbd_d (by omega)
          _ = (2 * d') * sDen := by ring
          _ ≤ M * sDen := Nat.mul_le_mul_right sDen (by omega)
          _ = sDen * M := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right this
    have ht_half : td ∈ type1HalfList rows split jMax :=
      mem_type1HalfList_iff.mpr ⟨had, hcd2, hcdj, by
        unfold isType1Half; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hrd_pos, hrd_lt⟩, hlt_half⟩⟩
    have hd'_hi := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hd'_a).2
    have hvgt : sNum * (rows.getD a defaultRow).vd < (rows.getD a defaultRow).vn * sDen := by
      have hmul : sNum * (rows.getD a defaultRow).vd * M < (rows.getD a defaultRow).vn * sDen * M := by
        calc _ = (sNum * M) * (rows.getD a defaultRow).vd := by ring
          _ < (d' * sDen) * (rows.getD a defaultRow).vd := Nat.mul_lt_mul_of_pos_right hbd_d (hall a (by omega)).2.1
          _ = (d' * (rows.getD a defaultRow).vd) * sDen := by ring
          _ ≤ ((rows.getD a defaultRow).vn * M) * sDen := Nat.mul_le_mul_right _ hd'_hi
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    obtain ⟨hueff_le, hueff_ud⟩ := uEffRow_le_of_row hv ha hvgt
    set rc := uEffRow rows split sNum sDen
    have hsDen_pos : 0 < sDen := Nat.mul_pos (hall ad (by omega)).1 (hall (ad + 1) (by omega)).1
    have hR_eq : W.filter (· > d') = W.filter (fun w => ¬ w < d') := by
      ext w; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hw, hgt⟩; exact ⟨hw, by omega⟩
      · rintro ⟨hw, hng⟩; refine ⟨hw, ?_⟩
        by_contra hle; have hwd : w = d' := by omega
        exact hd'_nA (hwd ▸ (Finset.mem_inter.mp hw).2)
    set pLeft := (W.filter (· < d')).card
    have hsum_lr : pLeft + (W.filter (· > d')).card = W.card := by
      rw [hR_eq]
      have := Finset.card_filter_add_card_filter_not (s := W) (p := (· < d'))
      omega
    have hp_pos : 1 ≤ pLeft := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hpd_lt⟩⟩
    have hp_lt : pLeft < W.card := by
      have hq_mem : q ∈ W.filter (· > d') := Finset.mem_filter.mpr ⟨hqW, hdq_lt⟩
      have hq_pos : 0 < (W.filter (· > d')).card := Finset.card_pos.mpr ⟨q, hq_mem⟩
      omega
    have hsbd : (pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud) * M < z0 * (rc.ud * sDen) := by
      have htmp := sum_split_lt_mul (P := (· < d'))
        ⟨p, Finset.mem_filter.mpr ⟨hpW, hpd_lt⟩⟩ (by rw [← hR_eq]; exact ⟨q, Finset.mem_filter.mpr ⟨hqW, hdq_lt⟩⟩)
        rfl (show (W.filter (fun w => ¬ w < d')).card = W.card - pLeft by rw [← hR_eq]; omega) hsum
        (fun w hw => by
          have hws := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 (hW_a (Finset.mem_filter.mp hw).1)).1
          have hmul : rc.un * M * (rows.getD a defaultRow).ud < w * rc.ud * (rows.getD a defaultRow).ud := by
            calc _ = (rc.un * (rows.getD a defaultRow).ud) * M := by ring
              _ ≤ ((rows.getD a defaultRow).un * rc.ud) * M := Nat.mul_le_mul_right _ hueff_le
              _ = ((rows.getD a defaultRow).un * M) * rc.ud := by ring
              _ < (w * (rows.getD a defaultRow).ud) * rc.ud := Nat.mul_lt_mul_of_pos_right hws hueff_ud
              _ = _ := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul)
        (fun w hw => by
          rw [← hR_eq] at hw
          exact lt_trans hbd_d (Nat.mul_lt_mul_of_pos_right (Finset.mem_filter.mp hw).2 hsDen_pos))
        hueff_ud hsDen_pos
      simpa only [← hR_eq, show (W.filter (· > d')).card = W.card - pLeft by omega,
                  show ((Wd.card - rd) * (rows.getD ad defaultRow).un * (rows.getD (ad + 1) defaultRow).ud +
                        rd * (rows.getD (ad + 1) defaultRow).un * (rows.getD ad defaultRow).ud) = sNum from rfl] using htmp
    have hchk_d1 : rc.ud * sDen ≤ 2 * (pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud) := by
      unfold checkDepth1Only at hd1
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd1
      have hspec := hd1 td ht_half (W.card - 2) (by omega) (pLeft - 1) (by omega)
      simp only [show W.card - 2 + 2 = W.card by omega, show pLeft - 1 + 1 = pLeft by omega] at hspec
      exact hspec
    have hcontr : (rc.ud * sDen) * M < (rc.ud * sDen) * M := by
      have h2pos : 0 < (2 : Nat) := by omega
      calc (rc.ud * sDen) * M
          ≤ (2 * (pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud)) * M := Nat.mul_le_mul_right M hchk_d1
        _ = 2 * ((pLeft * rc.un * sDen + (W.card - pLeft) * sNum * rc.ud) * M) := by ring
        _ < 2 * (z0 * (rc.ud * sDen)) := Nat.mul_lt_mul_of_pos_left hsbd h2pos
        _ = (2 * z0) * (rc.ud * sDen) := by ring
        _ ≤ M * (rc.ud * sDen) := Nat.mul_le_mul_right _ hz0_half
        _ = (rc.ud * sDen) * M := mul_comm _ _
    exact lt_irrefl _ hcontr
  intro z hz hzh
  have hcr : hasCross z := by
    by_contra hnc; exact (not_lt_of_ge hzh) (hno_del2_half z (Finset.mem_filter.mpr ⟨hz, hnc⟩))
  obtain ⟨a, m, n, ha, hc2, hcj, hltz, hsum, hw0_fn, wHi, hwHi_W, hwHi_gt⟩ := hcr
  have ha_lt_sp1 : a + 1 < split := by
    by_contra hge
    have ha_eq : a = split - 1 := by omega
    have hM_half : M ≤ 2 * wHi := by
      have hcut_eq : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd = M / 2 := by
        have h1 := cut_succ_gt_lo (M := M) hv (by omega : a + 1 < rows.length)
        have hsp_eq : a + 1 = split := by omega
        rw [hsp_eq] at h1
        have hu := hhi split (le_refl _) hslt
        have hmul : M / 2 ≤ (rows.getD split defaultRow).un * M / (rows.getD split defaultRow).ud := by
          refine (Nat.le_div_iff_mul_le (hall split hslt).1).mpr ?_
          have h2 : M / 2 * 2 ≤ M := Nat.div_mul_le_self M 2
          calc M / 2 * (rows.getD split defaultRow).ud
              ≤ M / 2 * (2 * (rows.getD split defaultRow).un) := Nat.mul_le_mul_left _ hu
            _ = (M / 2 * 2) * (rows.getD split defaultRow).un := by ring
            _ ≤ M * (rows.getD split defaultRow).un := Nat.mul_le_mul_right _ h2
            _ = (rows.getD split defaultRow).un * M := mul_comm _ _
        have hle_m : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd ≤ M / 2 := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
          have hq := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * M) (rows.getD a defaultRow).vd
          exact Nat.le_of_mul_le_mul_right (by
            calc (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * 2 * (rows.getD a defaultRow).vd
                = 2 * ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * (rows.getD a defaultRow).vd) := by ring
              _ ≤ 2 * ((rows.getD a defaultRow).vn * M) := Nat.mul_le_mul_left 2 hq
              _ = (2 * (rows.getD a defaultRow).vn) * M := by ring
              _ ≤ (rows.getD a defaultRow).vd * M := Nat.mul_le_mul_right M (hlo a ha)
              _ = M * (rows.getD a defaultRow).vd := mul_comm _ _) (hall a (by omega)).2.1
        omega
      omega
    have hne : (Finset.Icc m n ∩ A).Nonempty := Finset.card_pos.mp (by omega)
    have hmin_lt := hltz ((Finset.Icc m n ∩ A).min' hne) (Finset.min'_mem _ hne)
    have hw_lt := hltz wHi hwHi_W
    have hsum_ge : (Finset.Icc m n ∩ A).min' hne + wHi ≤ z := by
      rw [← hsum]
      have : ({(Finset.Icc m n ∩ A).min' hne, wHi} : Finset Nat) ⊆ Finset.Icc m n ∩ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Finset.min'_mem _ hne; exact hwHi_W]
      have hne_pair : (Finset.Icc m n ∩ A).min' hne ≠ wHi := by
        have := (Row.mem_toFinset.mp (hw0_fn hne)).2.1; omega
      calc _ = ∑ x ∈ ({(Finset.Icc m n ∩ A).min' hne, wHi} : Finset Nat), x := by
              rw [Finset.sum_pair hne_pair]
        _ ≤ _ := Finset.sum_le_sum_of_subset this
    have := hTpos _ (hA_sub (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2)
    omega
  exact ⟨a, m, n, ha_lt_sp1, hc2, hcj, hltz, hsum, hw0_fn, wHi, hwHi_W, hwHi_gt⟩

/-- **Main Soundness Theorem of `IntervalDelFast`: `|T \ A| ≤ dAll.length`!** -/
theorem checkExactDelAt_sound {rows : List Row} {split jMax M : Nat} {dHalf dAll : List Nat}
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hd1 : checkDepth1Only rows split jMax = true)
    (hchk : checkExactDelAt rows split jMax M dHalf dAll = true) :
    (unionRows rows M \ greedySet (unionRows rows M)).card ≤ dAll.length := by
  classical
  obtain ⟨_, hslt, _, hall, _, _, _, hlo, hhi⟩ := checkRowsValid_unpack hv
  simp only [checkExactDelAt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hmid⟩, h4⟩ := hchk
  set T := unionRows rows M
  set A := greedySet T
  set Del := T \ A
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv M hx)).1
  obtain ⟨hA_sub, hA_csf, hdel_wit⟩ := greedySet_props hTpos
  -- Step 1: Strong induction on `z`: if `2 * z ≤ M`, then `z ∈ Del ↔ z ∈ dHalf`!
  have hhalf_eq : ∀ z, 2 * z ≤ M → (z ∈ Del ↔ z ∈ dHalf) := by
    intro z
    induction z using Nat.strong_induction_on with
    | _ z ih =>
      intro hzh
      have hih_lt : ∀ x, x < z → (x ∈ A ↔ x ∈ T ∧ x ∉ dHalf) := by
        intro x hx
        have hxd := ih x hx (by omega)
        constructor
        · intro hxA; exact ⟨hA_sub hxA, fun hdh => (Finset.mem_sdiff.mp (hxd.mpr hdh)).2 hxA⟩
        · rintro ⟨hxT, hndh⟩; by_contra hxna; exact hndh (hxd.mp (Finset.mem_sdiff.mpr ⟨hxT, hxna⟩))
      constructor
      · -- Forward: `z ∈ Del → z ∈ dHalf`
        intro hzDel
        obtain ⟨a, m, n, ha, hc2, hcj, hltz, hsum, hw0_fn, wHi, hwHi_W, hwHi_gt⟩ :=
          exists_cross_of_del_half hv hpure hplen hjp hd1 z hzDel hzh
        set W := Finset.Icc m n ∩ A
        set ra := rows.getD a defaultRow; set rb := rows.getD (a + 1) defaultRow
        set cut := ra.vn * M / ra.vd
        set L := takeLeftIn ra M dHalf cut (jMax - 1)
        set R := takeRightIn rb M dHalf (cut + 1) (jMax - 1)
        have hcut_spec := h2 a (by omega)
        simp only [checkCutSums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcut_spec
        obtain ⟨⟨hLlen, hRlen⟩, hsums⟩ := hcut_spec
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        have hw0_a := hw0_fn hW_ne
        have hR_spec := takeRightIn_spec rb M dHalf (jMax - 1) (cut_succ_gt_lo hv (by omega : a + 1 < rows.length))
        have hW_adj : ∀ w ∈ W, w ∈ ra.toFinset M ∨ w ∈ rb.toFinset M := by
          intro w hw
          obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hw).2)
          have hab : a ≤ b := by
            by_contra hlt; push_neg at hlt
            exact (not_lt_of_ge (Finset.min'_le W w hw)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
          by_cases hle : b ≤ a + 1
          · rcases Nat.eq_or_lt_of_le hle with hbeq | hlt
            · exact Or.inr (by show w ∈ (rows.getD (a + 1) defaultRow).toFinset M; rwa [← hbeq])
            · have hba : b = a := by omega
              exact Or.inl (by show w ∈ (rows.getD a defaultRow).toFinset M; rwa [← hba])
          · exfalso
            have hR_in_A : ∀ y ∈ R, y ∈ A := fun y hy => by
              have hy_r := (hR_spec.2.2.1 y hy).1
              have hy_T : y ∈ T := Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), hy_r⟩
              have hy_lt : y < z := lt_trans (elem_lt_elem_of_row_lt hv (by omega : a + 1 < b) hb_lt hy_r hwb) (hltz w hw)
              exact (hih_lt y hy_lt).mpr ⟨hy_T, (hR_spec.2.2.1 y hy).2.2⟩
            exact (not_or.mpr
              ⟨fun h => by
                have := elem_lt_elem_of_row_lt hv (by omega : a < b) hb_lt h hwb; omega,
               fun h => by
                have := elem_lt_elem_of_row_lt hv (by omega : a + 1 < b) hb_lt h hwb; omega⟩)
              (cross_in_adj_rows hv (by omega) hcj hW_ne hw0_a hA_sub hRlen hR_in_A w hw)
        -- Partition `W` into `WL = W ∩ ra` and `WR = W ∩ rb`.
        set WL := W.filter (fun w => w ≤ cut)
        set WR := W.filter (fun w => cut < w)
        have hWR_eq_not : WR = W.filter (fun w => ¬ w ≤ cut) := by ext w; simp [WR]
        have hsum_card : WL.card + WR.card = W.card := by
          rw [hWR_eq_not]
          have := Finset.card_filter_add_card_filter_not (s := W) (p := fun w => w ≤ cut)
          omega
        have hWL_ne : WL.Nonempty := ⟨W.min' hW_ne, Finset.mem_filter.mpr
          ⟨Finset.min'_mem W hW_ne, (Row.mem_toFinset.mp hw0_a).2.1⟩⟩
        have hWR_ne : WR.Nonempty := ⟨wHi, Finset.mem_filter.mpr ⟨hwHi_W, hwHi_gt⟩⟩
        have hWL_pos : 1 ≤ WL.card := Finset.card_pos.mpr hWL_ne
        have hWR_pos : 1 ≤ WR.card := Finset.card_pos.mpr hWR_ne
        have hWL_eq := left_subset_take_eq (r := ra) (M := M) (x := cut) (cnt := jMax - 1)
          (k := WL.card) (excl := dHalf) (W := WL) le_rfl (by omega)
          (fun w hw => by
            obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
            have hwa : w ∈ ra.toFinset M := (hW_adj w hwW).resolve_right fun hwb => by
              have hcg : (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud = cut :=
                cut_succ_eq_lo (M := M) hv (by omega : a + 1 < rows.length)
              have hlb : (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud < w :=
                (Row.mem_toFinset.mp hwb).1
              omega
            exact ⟨hwa, hwle, ((hih_lt w (hltz w hwW)).mp (Finset.mem_inter.mp hwW).2).2⟩)
          (fun w hw y hy hwy hyc hynd => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hy⟩
            have hw_le_cut : w ≤ cut := (Finset.mem_filter.mp hw).2
            have hy_lt_wHi : y < wHi := by omega
            have hyA : y ∈ A := (hih_lt y (lt_trans hy_lt_wHi (hltz wHi hwHi_W))).mpr ⟨hyT, hynd⟩
            have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).1
            have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwHi_W).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, hyc⟩)
          rfl
        have hWR_eq := right_subset_take_eq (r := rb) (M := M) (x := cut + 1) (cnt := jMax - 1)
          (k := WR.card) (excl := dHalf) (W := WR) (cut_succ_gt_lo hv (by omega : a + 1 < rows.length)) (by omega)
          (fun w hw => by
            obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
            have hwb : w ∈ rb.toFinset M := (hW_adj w hwW).resolve_left fun hwa => by
              have := (Row.mem_toFinset.mp hwa).2.1; omega
            exact ⟨hwb, by omega, ((hih_lt w (hltz w hwW)).mp (Finset.mem_inter.mp hwW).2).2⟩)
          (fun w hw y hy hcy hyw hynd => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), hy⟩
            have hyA : y ∈ A := (hih_lt y (lt_trans hyw (hltz w hwW))).mpr ⟨hyT, hynd⟩
            have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem W hW_ne)).1).1
            have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).2
            have hmin_le := (Row.mem_toFinset.mp hw0_a).2.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, by omega⟩)
          rfl
        have hsum_eq : takeSum L WL.card + takeSum R WR.card = z := by
          unfold takeSum
          rw [← hWL_eq.2.2, ← hWR_eq.2.2]
          have : ∑ w ∈ WL, w + ∑ w ∈ WR, w = ∑ w ∈ W, w := by
            rw [hWR_eq_not]; exact Finset.sum_filter_add_sum_filter_not W (fun w => w ≤ cut) id
          omega
        have hspec := hsums (W.card - 2) (by omega) (WR.card - 1) (by omega)
        simp only [show W.card - 2 + 2 = W.card by omega, show WR.card - 1 + 1 = WR.card by omega,
          show W.card - WR.card = WL.card by omega] at hspec
        rw [hsum_eq] at hspec
        have hcond : (decide (z ≤ M) = true ∧ (!true || decide (2 * z ≤ M)) = true) ∧ inRowsAt rows M z = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, inRowsAt_iff]
          exact ⟨⟨by omega, Or.inr hzh⟩, (Finset.mem_sdiff.mp hzDel).1⟩
        rw [if_pos hcond] at hspec
        exact List.mem_toFinset.mp (by simpa [List.contains_eq_mem] using hspec)
      · -- Backward: `z ∈ dHalf → z ∈ Del`
        intro hzdh
        have hdz := h1 z hzdh
        simp only [inRowsAt_iff] at hdz
        obtain ⟨⟨_, hzT⟩, hwit⟩ := hdz
        simp only [isCrossWitness, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq, allLt, List.all_eq_true] at hwit
        obtain ⟨a, ha, dk, hdk, dr, hdr, ⟨⟨⟨⟨hnl, hr⟩, hsum⟩, hltL⟩, hltR⟩⟩ := hwit
        set k := dk + 2; set r := dr + 1; set nl := k - r
        set ra := rows.getD a defaultRow; set rb := rows.getD (a + 1) defaultRow
        set cut := ra.vn * M / ra.vd
        set L := takeLeftIn ra M dHalf cut (jMax - 1)
        set R := takeRightIn rb M dHalf (cut + 1) (jMax - 1)
        have hL_spec := takeLeftIn_spec ra M dHalf (jMax - 1) (le_refl cut)
        have hR_spec := takeRightIn_spec rb M dHalf (jMax - 1) (cut_succ_gt_lo hv (by omega : a + 1 < rows.length))
        have hLt_ne : L.take nl ≠ [] := by
          intro he; have := congrArg List.length he; simp only [List.length_take, List.length_nil] at this; omega
        have hRt_ne : R.take r ≠ [] := by
          intro he; have := congrArg List.length he; simp only [List.length_take, List.length_nil] at this; omega
        set p := (L.take nl).getLast hLt_ne
        set q := (R.take r).getLast hRt_ne
        have hp_mem : p ∈ L.take nl := List.getLast_mem hLt_ne
        have hq_mem : q ∈ R.take r := List.getLast_mem hRt_ne
        have hp_L : p ∈ L := List.mem_of_mem_take hp_mem
        have hq_R : q ∈ R := List.mem_of_mem_take hq_mem
        have hpw_L : (L.take nl).Pairwise (· > ·) := hL_spec.1.sublist (List.take_sublist nl L)
        have hpw_R : (R.take r).Pairwise (· < ·) := hR_spec.1.sublist (List.take_sublist r R)
        have hp_min : ∀ y ∈ L.take nl, p ≤ y := fun y hy => by
          rw [show p = (L.take nl).getLast hLt_ne from rfl]
          have hpair : ∀ (xs : List Nat) (hne : xs ≠ []), xs.Pairwise (· > ·) →
              ∀ y ∈ xs, xs.getLast hne ≤ y := by
            intro xs; induction xs with
            | nil => intro h; exact (h rfl).elim
            | cons x xt ih =>
              intro hne hp y hy
              cases xt with
              | nil => simp at hy ⊢; omega
              | cons x2 xt2 =>
                simp only [List.getLast_cons_cons]
                rcases List.mem_cons.mp hy with rfl | hy'
                · have := (List.pairwise_cons.mp hp).1 ((x2 :: xt2).getLast (by simp)) (List.getLast_mem (by simp)); omega
                · exact ih (by simp) (List.pairwise_cons.mp hp).2 y hy'
          exact hpair _ hLt_ne hpw_L y hy
        have hq_max : ∀ y ∈ R.take r, y ≤ q := fun y hy => by
          rw [show q = (R.take r).getLast hRt_ne from rfl]
          have hpair : ∀ (xs : List Nat) (hne : xs ≠ []), xs.Pairwise (· < ·) →
              ∀ y ∈ xs, y ≤ xs.getLast hne := by
            intro xs; induction xs with
            | nil => intro h; exact (h rfl).elim
            | cons x xt ih =>
              intro hne hp y hy
              cases xt with
              | nil => simp at hy ⊢; omega
              | cons x2 xt2 =>
                simp only [List.getLast_cons_cons]
                rcases List.mem_cons.mp hy with rfl | hy'
                · have := (List.pairwise_cons.mp hp).1 ((x2 :: xt2).getLast (by simp)) (List.getLast_mem (by simp)); omega
                · exact ih (by simp) (List.pairwise_cons.mp hp).2 y hy'
          exact hpair _ hRt_ne hpw_R y hy
        have hIcc_eq : Finset.Icc p q ∩ A = (L.take nl ++ R.take r).toFinset := by
          ext x; constructor
          · intro hx
            obtain ⟨hxI, hxA⟩ := Finset.mem_inter.mp hx
            have hxp := (Finset.mem_Icc.mp hxI).1; have hxq := (Finset.mem_Icc.mp hxI).2
            have hx_lt : x < z := lt_of_le_of_lt hxq (hltR q hq_mem)
            have ⟨hxT, hxnd⟩ := (hih_lt x hx_lt).mp hxA
            obtain ⟨b, ⟨hb_lt, hxb⟩, _⟩ := unique_row_of_mem hv hxT
            have hab : a ≤ b := by
              by_contra hlt; push_neg at hlt
              exact (not_lt_of_ge hxp) (elem_lt_elem_of_row_lt hv hlt (by omega) hxb (hL_spec.2.2.1 p hp_L).1)
            have hba : b ≤ a + 1 := by
              by_contra hgt; push_neg at hgt
              exact (not_lt_of_ge hxq) (elem_lt_elem_of_row_lt hv hgt hb_lt (hR_spec.2.2.1 q hq_R).1 hxb)
            rw [List.mem_toFinset, List.mem_append]
            rcases Nat.eq_or_lt_of_le hba with hbeq | hlt
            · right
              have hxb' : x ∈ rb.toFinset M := by show x ∈ (rows.getD (a + 1) defaultRow).toFinset M; rwa [← hbeq]
              have hx_gt : cut + 1 ≤ x := by
                have h1 : rb.un * M / rb.ud < x := (Row.mem_toFinset.mp hxb').1
                have h2 : rb.un * M / rb.ud = cut := cut_succ_eq_lo (M := M) hv (by omega : a + 1 < rows.length)
                omega
              by_cases hxin : x ∈ R
              · by_contra hnt
                have hpos_x : ∀ y ∈ R.take r, y < x := by
                  intro y hy; by_contra hge
                  have hy_ne : y ≠ x := fun h => hnt (h ▸ hy)
                  have hlt_xy : x < y := by omega
                  -- Since R is pairwise (<) and y ∈ R.take r, x < y forces x ∈ R.take r!
                  have : ∀ (xs : List Nat) (t : Nat), xs.Pairwise (· < ·) →
                      x ∈ xs → ∀ y ∈ xs.take t, x < y → x ∈ xs.take t := by
                    intro xs; induction xs with
                    | nil => intro _ _ h; simp at h
                    | cons u ut ih =>
                      intro t hp hxu y hy hxy
                      cases t with
                      | zero => simp at hy
                      | succ t' =>
                        simp only [List.pairwise_cons] at hp
                        rcases List.mem_cons.mp hxu with rfl | hxt
                        · exact List.mem_cons_self
                        · simp only [List.take_succ_cons, List.mem_cons] at hy ⊢
                          rcases hy with rfl | hyt
                          · have := hp.1 x hxt; omega
                          · exact Or.inr (ih t' hp.2 hxt y hyt hxy)
                  exact hnt (this R r hR_spec.1 hxin y hy hlt_xy)
                exact (not_lt_of_ge hxq) (hpos_x q hq_mem)
              · exfalso
                have hlt_xq : x < q := by
                  by_contra hge
                  have hxeq : x = q := by have := hq_max q hq_mem; omega
                  exact hxin (hxeq ▸ hq_R)
                exact hxin ((hR_spec.2.2.2 x hxb' hx_gt hxnd).2 q hq_R hlt_xq)
            · left
              have hba' : b = a := by omega
              have hxb' : x ∈ ra.toFinset M := by show x ∈ (rows.getD a defaultRow).toFinset M; rwa [← hba']
              have hx_le : x ≤ cut := (Row.mem_toFinset.mp hxb').2.1
              by_cases hxin : x ∈ L
              · by_contra hnt
                have hpos_x : ∀ y ∈ L.take nl, x < y := by
                  intro y hy; by_contra hge
                  have hy_ne : y ≠ x := fun h => hnt (h ▸ hy)
                  have hlt_yx : y < x := by omega
                  have : ∀ (xs : List Nat) (t : Nat), xs.Pairwise (· > ·) →
                      x ∈ xs → ∀ y ∈ xs.take t, y < x → x ∈ xs.take t := by
                    intro xs; induction xs with
                    | nil => intro _ _ h; simp at h
                    | cons u ut ih =>
                      intro t hp hxu y hy hxy
                      cases t with
                      | zero => simp at hy
                      | succ t' =>
                        simp only [List.pairwise_cons] at hp
                        rcases List.mem_cons.mp hxu with rfl | hxt
                        · exact List.mem_cons_self
                        · simp only [List.take_succ_cons, List.mem_cons] at hy ⊢
                          rcases hy with rfl | hyt
                          · have := hp.1 x hxt; omega
                          · exact Or.inr (ih t' hp.2 hxt y hyt hxy)
                  exact hnt (this L nl hL_spec.1 hxin y hy hlt_yx)
                exact (not_lt_of_ge hxp) (hpos_x p hp_mem)
              · exfalso
                have hlt_px : p < x := by
                  by_contra hge
                  have hxeq : x = p := by omega
                  exact hxin (hxeq ▸ hp_L)
                exact hxin ((hL_spec.2.2.2 x hxb' hx_le hxnd).2 p hp_L hlt_px)
          · intro hx
            rw [List.mem_toFinset, List.mem_append] at hx
            rcases hx with hxl | hxr
            · have hp' := hp_min x hxl
              have hq' := le_trans (hL_spec.2.2.1 x (List.mem_of_mem_take hxl)).2.1
                (le_trans (by omega : cut ≤ cut + 1) (hR_spec.2.2.1 q hq_R).2.1)
              have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), (hL_spec.2.2.1 x (List.mem_of_mem_take hxl)).1⟩
              exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hp', hq'⟩,
                (hih_lt x (hltL x hxl)).mpr ⟨hxT, (hL_spec.2.2.1 x (List.mem_of_mem_take hxl)).2.2⟩⟩
            · have hp' := le_trans (hL_spec.2.2.1 p hp_L).2.1
                (le_trans (by omega : cut ≤ cut + 1) (hR_spec.2.2.1 x (List.mem_of_mem_take hxr)).2.1)
              have hq' := hq_max x hxr
              have hxT : x ∈ T := Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), (hR_spec.2.2.1 x (List.mem_of_mem_take hxr)).1⟩
              exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨hp', hq'⟩,
                (hih_lt x (hltR x hxr)).mpr ⟨hxT, (hR_spec.2.2.1 x (List.mem_of_mem_take hxr)).2.2⟩⟩
        have hnd_app : (L.take nl ++ R.take r).Nodup :=
          List.nodup_append.mpr ⟨hpw_L.imp (by omega), hpw_R.imp (by omega), fun x hxl y hxr heq => by
            have h1 : x ≤ cut := (hL_spec.2.2.1 x (List.mem_of_mem_take hxl)).2.1
            have h2 : cut + 1 ≤ y := (hR_spec.2.2.1 y (List.mem_of_mem_take hxr)).2.1
            omega⟩
        have hcard_blk : 2 ≤ (Finset.Icc p q ∩ A).card := by
          have hlen_l : (L.take nl).length = nl := by rw [List.length_take]; omega
          have hlen_r : (R.take r).length = r := by rw [List.length_take]; omega
          rw [hIcc_eq, List.toFinset_card_of_nodup hnd_app, List.length_append, hlen_l, hlen_r]
          change 2 ≤ (dk + 2 - (dr + 1)) + (dr + 1); omega
        have hsum_blk : ∑ x ∈ Finset.Icc p q ∩ A, x = z := by
          rw [hIcc_eq, List.sum_toFinset _ hnd_app, List.map_id', List.sum_append]; exact hsum
        have hz_nA : z ∉ A := fun h => (hA_csf p q hcard_blk) (by rwa [hsum_blk])
        exact Finset.mem_sdiff.mpr ⟨hzT, hz_nA⟩
  -- Step 2: Prove `Del ⊆ dAll.toFinset` using checks 3, `checkMidCut`, and 4!
  have hDel_sub : Del ⊆ dAll.toFinset := by
    intro z hzDel
    obtain ⟨m, n, hc2, hltz, hsum⟩ := hdel_wit z hzDel
    set W := Finset.Icc m n ∩ A
    have hWsubT : W ⊆ T := Finset.inter_subset_right.trans hA_sub
    have hzM : z ≤ M := (Finset.mem_Icc.mp (unionRows_subset_Icc hv M (Finset.mem_sdiff.mp hzDel).1)).2
    have hcj : W.card ≤ jMax := card_le_jMax_of_sum_le hv hWsubT (by omega)
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ⟨ha_lt, hw0_a⟩, _⟩ := unique_row_of_mem hv (hWsubT (Finset.min'_mem W hW_ne))
    have ha_sp : a < split := by
      by_contra hge; push_neg at hge
      have hbd := (row_strict_bounds (hall a ha_lt).1 (hall a ha_lt).2.1 hw0_a).1
      have hha := hhi a hge ha_lt
      have hw0_half : M < 2 * W.min' hW_ne := by
        have h1 : M * (rows.getD a defaultRow).ud ≤ 2 * (rows.getD a defaultRow).un * M := by
          calc M * (rows.getD a defaultRow).ud = (rows.getD a defaultRow).ud * M := mul_comm _ _
            _ ≤ (2 * (rows.getD a defaultRow).un) * M := Nat.mul_le_mul_right M hha
        exact Nat.lt_of_mul_lt_mul_right (by linarith [Nat.mul_lt_mul_of_pos_left hbd (by omega : 0 < 2)])
      have hsum_ge : 2 * W.min' hW_ne ≤ ∑ w ∈ W, w := by
        have := Finset.card_nsmul_le_sum W id (W.min' hW_ne) (fun w hw => Finset.min'_le W w hw)
        simp only [smul_eq_mul, id_eq] at this; exact le_trans (Nat.mul_le_mul_right _ hc2) this
      omega
    have hA_iff_dh : ∀ x, 2 * x ≤ M → (x ∈ A ↔ x ∈ T ∧ x ∉ dHalf) := fun x hxh =>
      ⟨fun hxA => ⟨hA_sub hxA, fun hdh => (Finset.mem_sdiff.mp ((hhalf_eq x hxh).mpr hdh)).2 hxA⟩,
       fun ⟨hxT, hndh⟩ => by by_contra hna; exact hndh ((hhalf_eq x hxh).mp (Finset.mem_sdiff.mpr ⟨hxT, hna⟩))⟩
    by_cases hsub_a : W ⊆ (rows.getD a defaultRow).toFinset M
    · -- Case `Del2`: pure-row witness inside `row_a`, straddling some `d' ∈ dHalf`!
      have hnot_pure : ¬ (∀ x ∈ (rows.getD a defaultRow).toFinset M,
          ∀ p ∈ W, ∀ q ∈ W, p ≤ x → x ≤ q → x ∈ W) := fun hp =>
        checkPureRows_sound hv hpure hplen hjp ha_sp hsub_a hp hc2 hcj hsum (Finset.mem_sdiff.mp hzDel).1
      push_neg at hnot_pure
      obtain ⟨d', hd'_a, p, hpW, q, hqW, hpd, hdq, hd'_nW⟩ := hnot_pure
      have hd'_nA : d' ∉ A := fun hdA => hd'_nW (Finset.mem_inter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hpW).1).1; omega,
                             by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hqW).1).2; omega⟩, hdA⟩)
      have hd'_T : d' ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hd'_a⟩
      have hd'_half : 2 * d' ≤ M := by
        have hbd := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hd'_a).2
        have hva := hlo a ha_sp
        exact Nat.le_of_mul_le_mul_right (by
          calc 2 * d' * (rows.getD a defaultRow).vd = 2 * (d' * (rows.getD a defaultRow).vd) := by ring
            _ ≤ 2 * ((rows.getD a defaultRow).vn * M) := Nat.mul_le_mul_left 2 hbd
            _ = (2 * (rows.getD a defaultRow).vn) * M := by ring
            _ ≤ (rows.getD a defaultRow).vd * M := Nat.mul_le_mul_right M hva
            _ = M * (rows.getD a defaultRow).vd := mul_comm _ _) (hall a (by omega)).2.1
      have hd'_dh : d' ∈ dHalf := (hhalf_eq d' hd'_half).mp (Finset.mem_sdiff.mpr ⟨hd'_T, hd'_nA⟩)
      have hfind_a : findEmitRow rows split M d' = some a := by
        unfold findEmitRow
        cases hf : (List.range split).find? (fun i => inRowAt (rows.getD i defaultRow) M d') with
        | none =>
          have := List.find?_eq_none.mp hf a (List.mem_range.mpr ha_sp)
          exact (this (inRowAt_iff.mpr hd'_a)).elim
        | some i =>
          have hi_lt : i < split := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hi_in : d' ∈ (rows.getD i defaultRow).toFinset M := inRowAt_iff.mp (List.find?_some (p := fun j => inRowAt (rows.getD j defaultRow) M d') hf)
          have heq : i = a := by
            obtain ⟨_, _, huniq⟩ := unique_row_of_mem hv hd'_T
            exact (huniq i ⟨by omega, hi_in⟩).trans (huniq a ⟨by omega, hd'_a⟩).symm
          exact congrArg some heq
      have h2_spec := h4 d' hd'_dh
      simp only [checkDel2At, hfind_a, List.all_eq_true, List.mem_range] at h2_spec
      set ra := rows.getD a defaultRow
      set WL := W.filter (· < d'); set WR := W.filter (· > d')
      have hR_eq : WR = W.filter (fun w => ¬ w < d') := by
        ext w; simp only [WR, Finset.mem_filter]; constructor
        · rintro ⟨hw, hgt⟩; exact ⟨hw, by omega⟩
        · rintro ⟨hw, hng⟩; refine ⟨hw, ?_⟩
          by_contra hle; have hwd : w = d' := by omega
          exact hd'_nA (hwd ▸ (Finset.mem_inter.mp hw).2)
      have hsum_lr : WL.card + WR.card = W.card := by
        rw [hR_eq]; exact Finset.card_filter_add_card_filter_not _
      have hpd_lt : p < d' := by by_contra hle; exact hd'_nW (by rwa [show d' = p by omega])
      have hdq_lt : d' < q := by by_contra hle; exact hd'_nW (by rwa [show d' = q by omega])
      have hWL_pos : 1 ≤ WL.card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hpd_lt⟩⟩
      have hWR_pos : 1 ≤ WR.card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqW, hdq_lt⟩⟩
      have hrow_half : ∀ y ∈ ra.toFinset M, 2 * y ≤ M := fun y hy => by
        have hbd := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hy).2
        have hva := hlo a ha_sp
        exact Nat.le_of_mul_le_mul_right (by
          calc 2 * y * ra.vd = 2 * (y * ra.vd) := by ring
            _ ≤ 2 * (ra.vn * M) := Nat.mul_le_mul_left 2 hbd
            _ = (2 * ra.vn) * M := by ring
            _ ≤ ra.vd * M := Nat.mul_le_mul_right M hva
            _ = M * ra.vd := mul_comm _ _) (hall a (by omega)).2.1
      have hWL_eq := left_subset_take_eq (r := ra) (M := M) (x := d' - 1) (cnt := jMax - 1)
        (k := WL.card) (excl := dHalf) (W := WL) (by have := (Row.mem_toFinset.mp hd'_a).2.1; omega) (by omega)
        (fun w hw => by
          obtain ⟨hwW, hwl⟩ := Finset.mem_filter.mp hw
          exact ⟨hsub_a hwW, by omega, ((hA_iff_dh w (hrow_half w (hsub_a hwW))).mp (Finset.mem_inter.mp hwW).2).2⟩)
        (fun w hw y hy hwy hyd hynd => by
          have hwW := (Finset.mem_filter.mp hw).1
          have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hy⟩
          have hyA : y ∈ A := (hA_iff_dh y (hrow_half y hy)).mpr ⟨hyT, hynd⟩
          have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).1
          have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hqW).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, by omega⟩)
        rfl
      have hWR_eq := right_subset_take_eq (r := ra) (M := M) (x := d' + 1) (cnt := jMax - 1)
        (k := WR.card) (excl := dHalf) (W := WR) (by have := (Row.mem_toFinset.mp hd'_a).1; omega) (by omega)
        (fun w hw => by
          obtain ⟨hwW, hwg⟩ := Finset.mem_filter.mp hw
          exact ⟨hsub_a hwW, by omega, ((hA_iff_dh w (hrow_half w (hsub_a hwW))).mp (Finset.mem_inter.mp hwW).2).2⟩)
        (fun w hw y hy hdy hyw hynd => by
          have hwW := (Finset.mem_filter.mp hw).1
          have hyT : y ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hy⟩
          have hyA : y ∈ A := (hA_iff_dh y (hrow_half y hy)).mpr ⟨hyT, hynd⟩
          have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hpW).1).1
          have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, by omega⟩)
        rfl
      have hsum_eq : takeSum (takeLeftIn ra M dHalf (d' - 1) (jMax - 1)) WL.card +
          takeSum (takeRightIn ra M dHalf (d' + 1) (jMax - 1)) WR.card = z := by
        unfold takeSum; rw [← hWL_eq.2.2, ← hWR_eq.2.2, hR_eq, Finset.sum_filter_add_sum_filter_not]; exact hsum
      have hsp := h2_spec (W.card - 2) (by omega) (WL.card - 1) (by omega)
      simp only [show W.card - 2 + 2 = W.card by omega, show WL.card - 1 + 1 = WL.card by omega,
        show W.card - WL.card = WR.card by omega,
        show (decide (WL.card ≤ (takeLeftIn ra M dHalf (d' - 1) (jMax - 1)).length) &&
              decide (WR.card ≤ (takeRightIn ra M dHalf (d' + 1) (jMax - 1)).length)) = true by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hWL_eq.1, hWR_eq.1⟩,
        ↓reduceIte, hsum_eq,
        show (decide (z ≤ M) && inRowsAt rows M z) = true by
          simp only [Bool.and_eq_true, decide_eq_true_eq, inRowsAt_iff]
          exact ⟨hzM, (Finset.mem_sdiff.mp hzDel).1⟩,
        List.contains_eq_mem, decide_eq_true_eq] at hsp
      exact List.mem_toFinset.mpr hsp
    · -- Case `Del1`: crossing witness at cut `a`.
      rw [Finset.not_subset] at hsub_a
      obtain ⟨wHi, hwHi_W, hwHi_na⟩ := hsub_a
      have hwHi_gt : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd < wHi := by
        by_contra hle; push_neg at hle
        obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hA_sub (Finset.mem_inter.mp hwHi_W).2)
        have hab : a ≤ b := by
          by_contra hlt; push_neg at hlt
          exact (not_lt_of_ge (Finset.min'_le W wHi hwHi_W)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
        have hba : b ≤ a := by
          by_contra hgt; push_neg at hgt
          have hlo_b : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd ≤
              (rows.getD b defaultRow).un * M / (rows.getD b defaultRow).ud := by
            have hch := chain_le hv a b hgt hb_lt
            refine (Nat.le_div_iff_mul_le (hall b hb_lt).1).mpr ?_
            have hq := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * M) (rows.getD a defaultRow).vd
            have hmul : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * (rows.getD b defaultRow).ud * (rows.getD a defaultRow).vd ≤
                (rows.getD b defaultRow).un * M * (rows.getD a defaultRow).vd := by
              calc _ = ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * (rows.getD a defaultRow).vd) * (rows.getD b defaultRow).ud := by ring
                _ ≤ ((rows.getD a defaultRow).vn * M) * (rows.getD b defaultRow).ud := Nat.mul_le_mul_right _ hq
                _ = ((rows.getD a defaultRow).vn * (rows.getD b defaultRow).ud) * M := by ring
                _ ≤ ((rows.getD b defaultRow).un * (rows.getD a defaultRow).vd) * M := Nat.mul_le_mul_right _ hch
                _ = _ := by ring
            exact Nat.le_of_mul_le_mul_right hmul (hall a (by omega)).2.1
          have := (Row.mem_toFinset.mp hwb).1
          omega
        have hbeq : b = a := by omega
        exact hwHi_na (hbeq ▸ hwb)
      by_cases ha_sp1 : a + 1 < split
      · set ra := rows.getD a defaultRow; set rb := rows.getD (a + 1) defaultRow
        set cut := ra.vn * M / ra.vd
        set L := takeLeftIn ra M dHalf cut (jMax - 1)
        set R := takeRightIn rb M dHalf (cut + 1) (jMax - 1)
        have hcut_spec := h3 a (by omega)
        simp only [checkCutSums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcut_spec
        obtain ⟨⟨hLlen, hRlen⟩, hsums⟩ := hcut_spec
        have hrow_half_a : ∀ y ∈ ra.toFinset M, 2 * y ≤ M := fun y hy => by
          have hbd := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hy).2
          have hva := hlo a ha_sp
          exact Nat.le_of_mul_le_mul_right (by
            calc 2 * y * ra.vd = 2 * (y * ra.vd) := by ring
              _ ≤ 2 * (ra.vn * M) := Nat.mul_le_mul_left 2 hbd
              _ = (2 * ra.vn) * M := by ring
              _ ≤ ra.vd * M := Nat.mul_le_mul_right M hva
              _ = M * ra.vd := mul_comm _ _) (hall a (by omega)).2.1
        have hrow_half_b : ∀ y ∈ rb.toFinset M, 2 * y ≤ M := fun y hy => by
          have hbd := (row_strict_bounds (hall (a + 1) (by omega)).1 (hall (a + 1) (by omega)).2.1 hy).2
          have hvb := hlo (a + 1) ha_sp1
          exact Nat.le_of_mul_le_mul_right (by
            calc 2 * y * rb.vd = 2 * (y * rb.vd) := by ring
              _ ≤ 2 * (rb.vn * M) := Nat.mul_le_mul_left 2 hbd
              _ = (2 * rb.vn) * M := by ring
              _ ≤ rb.vd * M := Nat.mul_le_mul_right M hvb
              _ = M * rb.vd := mul_comm _ _) (hall (a + 1) (by omega)).2.1
        have hR_spec := takeRightIn_spec rb M dHalf (jMax - 1) (cut_succ_gt_lo hv (by omega : a + 1 < rows.length))
        have hR_in_A : ∀ y ∈ R, y ∈ A := fun y hy => by
          have hy_r := (hR_spec.2.2.1 y hy).1
          exact (hA_iff_dh y (hrow_half_b y hy_r)).mpr
            ⟨Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), hy_r⟩, (hR_spec.2.2.1 y hy).2.2⟩
        have hW_adj := cross_in_adj_rows hv (by omega) hcj hW_ne hw0_a hA_sub hRlen hR_in_A
        set WL := W.filter (fun w => w ≤ cut); set WR := W.filter (fun w => cut < w)
        have hWR_eq_not : WR = W.filter (fun w => ¬ w ≤ cut) := by ext w; simp [WR]
        have hsum_card : WL.card + WR.card = W.card := by
          rw [hWR_eq_not]
          have := Finset.card_filter_add_card_filter_not (s := W) (p := fun w => w ≤ cut)
          omega
        have hWL_pos : 1 ≤ WL.card := Finset.card_pos.mpr ⟨W.min' hW_ne, Finset.mem_filter.mpr
          ⟨Finset.min'_mem W hW_ne, (Row.mem_toFinset.mp hw0_a).2.1⟩⟩
        have hWR_pos : 1 ≤ WR.card := Finset.card_pos.mpr ⟨wHi, Finset.mem_filter.mpr ⟨hwHi_W, hwHi_gt⟩⟩
        have hWL_eq := left_subset_take_eq (r := ra) (M := M) (x := cut) (cnt := jMax - 1)
          (k := WL.card) (excl := dHalf) (W := WL) le_rfl (by omega)
          (fun w hw => by
            obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
            have hwa : w ∈ ra.toFinset M := (hW_adj w hwW).resolve_right fun hwb => by
              have hcg : (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud = cut :=
                cut_succ_eq_lo (M := M) hv (by omega : a + 1 < rows.length)
              have hlb : (rows.getD (a + 1) defaultRow).un * M / (rows.getD (a + 1) defaultRow).ud < w :=
                (Row.mem_toFinset.mp hwb).1
              omega
            exact ⟨hwa, hwle, ((hA_iff_dh w (hrow_half_a w hwa)).mp (Finset.mem_inter.mp hwW).2).2⟩)
          (fun w hw y hy hwy hyc hynd => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hyA : y ∈ A := (hA_iff_dh y (hrow_half_a y hy)).mpr
              ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hy⟩, hynd⟩
            have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).1
            have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwHi_W).1).2
            have hw_lt : y < wHi := by omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, hyc⟩)
          rfl
        have hWR_eq := right_subset_take_eq (r := rb) (M := M) (x := cut + 1) (cnt := jMax - 1)
          (k := WR.card) (excl := dHalf) (W := WR) (cut_succ_gt_lo hv (by omega : a + 1 < rows.length)) (by omega)
          (fun w hw => by
            obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
            have hwb : w ∈ rb.toFinset M := (hW_adj w hwW).resolve_left fun hwa => by
              have hle : w ≤ cut := (Row.mem_toFinset.mp hwa).2.1
              omega
            exact ⟨hwb, by omega, ((hA_iff_dh w (hrow_half_b w hwb)).mp (Finset.mem_inter.mp hwW).2).2⟩)
          (fun w hw y hy hcy hyw hynd => by
            have hwW := (Finset.mem_filter.mp hw).1
            have hyA : y ∈ A := (hA_iff_dh y (hrow_half_b y hy)).mpr
              ⟨Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), hy⟩, hynd⟩
            have hm1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem W hW_ne)).1).1
            have hn2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwW).1).2
            have hmin_le := (Row.mem_toFinset.mp hw0_a).2.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA⟩, by omega⟩)
          rfl
        have hsum_eq : takeSum L WL.card + takeSum R WR.card = z := by
          unfold takeSum; rw [← hWL_eq.2.2, ← hWR_eq.2.2]
          rw [hWR_eq_not, Finset.sum_filter_add_sum_filter_not]; exact hsum
        have hsp := hsums (W.card - 2) (by omega) (WR.card - 1) (by omega)
        simp only [show W.card - 2 + 2 = W.card by omega, show WR.card - 1 + 1 = WR.card by omega,
          show W.card - WR.card = WL.card by omega] at hsp
        rw [hsum_eq] at hsp
        have hcond : (decide (z ≤ M) = true ∧ (!false || decide (2 * z ≤ M)) = true) ∧ inRowsAt rows M z = true := by
          simp only [Bool.not_false, Bool.true_or, decide_eq_true_eq, inRowsAt_iff, and_true]
          exact ⟨hzM, (Finset.mem_sdiff.mp hzDel).1⟩
        rw [if_pos hcond] at hsp
        exact List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using hsp)
      · -- Boundary cut `a = split - 1` (`1/2`): unconditional sound check for ALL `M` (even or odd)!
        have ha_eq : a = split - 1 := by omega
        have hcut_eq : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd = M / 2 := by
          have h1 := cut_succ_gt_lo (M := M) hv (by omega : a + 1 < rows.length)
          have hsp_eq : a + 1 = split := by omega
          rw [hsp_eq] at h1
          have hmul : M / 2 ≤ (rows.getD split defaultRow).un * M / (rows.getD split defaultRow).ud := by
            refine (Nat.le_div_iff_mul_le (hall split hslt).1).mpr ?_
            calc M / 2 * (rows.getD split defaultRow).ud
                ≤ M / 2 * (2 * (rows.getD split defaultRow).un) := Nat.mul_le_mul_left _ (hhi split (le_refl _) hslt)
              _ = (M / 2 * 2) * (rows.getD split defaultRow).un := by ring
              _ ≤ M * (rows.getD split defaultRow).un := Nat.mul_le_mul_right _ (Nat.div_mul_le_self M 2)
              _ = (rows.getD split defaultRow).un * M := mul_comm _ _
          have hle_m : (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd ≤ M / 2 := by
            refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
            have hq := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * M) (rows.getD a defaultRow).vd
            exact Nat.le_of_mul_le_mul_right (by
              calc (rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * 2 * (rows.getD a defaultRow).vd
                  = 2 * ((rows.getD a defaultRow).vn * M / (rows.getD a defaultRow).vd * (rows.getD a defaultRow).vd) := by ring
                _ ≤ 2 * ((rows.getD a defaultRow).vn * M) := Nat.mul_le_mul_left 2 hq
                _ = (2 * (rows.getD a defaultRow).vn) * M := by ring
                _ ≤ (rows.getD a defaultRow).vd * M := Nat.mul_le_mul_right M (hlo a ha_sp)
                _ = M * (rows.getD a defaultRow).vd := mul_comm _ _) (hall a (by omega)).2.1
          omega
        unfold checkMidCut at hmid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmid
        obtain ⟨hu4, hmid_list⟩ := hmid
        rw [← ha_eq] at hu4 hmid_list
        set ra := rows.getD a defaultRow
        have hrow_half_a : ∀ y ∈ ra.toFinset M, 2 * y ≤ M := fun y hy => by
          have hbd := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hy).2
          have hva := hlo a ha_sp
          exact Nat.le_of_mul_le_mul_right (by
            calc 2 * y * ra.vd = 2 * (y * ra.vd) := by ring
              _ ≤ 2 * (ra.vn * M) := Nat.mul_le_mul_left 2 hbd
              _ = (2 * ra.vn) * M := by ring
              _ ≤ ra.vd * M := Nat.mul_le_mul_right M hva
              _ = M * ra.vd := mul_comm _ _) (hall a (by omega)).2.1
        have hw0_pos : 4 * W.min' hW_ne > M := by
          have hbd := (row_strict_bounds (hall a (by omega)).1 (hall a (by omega)).2.1 hw0_a).1
          exact Nat.lt_of_mul_lt_mul_right (by
            calc M * ra.ud ≤ (4 * ra.un) * M := by rw [mul_comm M]; exact Nat.mul_le_mul_right M hu4
              _ = 4 * (ra.un * M) := by ring
              _ < 4 * (W.min' hW_ne * ra.ud) := Nat.mul_lt_mul_of_pos_left hbd (by omega)
              _ = (4 * W.min' hW_ne) * ra.ud := by ring)
        -- `|W| = 2` since any 3 elements sum to `> M`!
        have hcard2 : W.card = 2 := by
          by_contra hne2
          have hge3 : 3 ≤ W.card := by omega
          have hW_er2_ne : ((W.erase (W.min' hW_ne)).erase wHi).Nonempty :=
            Finset.card_pos.mp (by
              have hwHi_er : wHi ∈ W.erase (W.min' hW_ne) :=
                Finset.mem_erase.mpr ⟨by have := (Row.mem_toFinset.mp hw0_a).2.1; omega, hwHi_W⟩
              rw [Finset.card_erase_of_mem hwHi_er, Finset.card_erase_of_mem (Finset.min'_mem W hW_ne)]; omega)
          obtain ⟨w3, hw3⟩ := hW_er2_ne
          have hw3_ne_wHi := (Finset.mem_erase.mp hw3).1
          have hw3_ne_min := (Finset.mem_erase.mp (Finset.mem_erase.mp hw3).2).1
          have hw3_W := (Finset.mem_erase.mp (Finset.mem_erase.mp hw3).2).2
          have hw3_ge : W.min' hW_ne ≤ w3 := Finset.min'_le W w3 hw3_W
          have hsum3 : W.min' hW_ne + wHi + w3 ≤ z := by
            rw [← hsum]
            have hsub3 : ({W.min' hW_ne, wHi, w3} : Finset Nat) ⊆ W := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl <;> [exact Finset.min'_mem W hW_ne; exact hwHi_W; exact hw3_W]
            have hmin_ne_wHi : W.min' hW_ne ≠ wHi := by have := (Row.mem_toFinset.mp hw0_a).2.1; omega
            have hpair_s : ∑ t ∈ ({W.min' hW_ne, wHi, w3} : Finset Nat), t = W.min' hW_ne + wHi + w3 := by
              rw [Finset.sum_insert (by simp [hmin_ne_wHi, Ne.symm hw3_ne_min]),
                  Finset.sum_pair (Ne.symm hw3_ne_wHi)]; omega
            rw [← hpair_s]; exact Finset.sum_le_sum_of_subset hsub3
          omega
        -- Therefore `W = {x0, wHi}` where `x0 = W.min' hW_ne` is in `ra`, `≤ M/2`, `∉ dHalf`!
        set x0 := W.min' hW_ne
        have hW_eq_pair : W = {x0, wHi} := by
          have hmin_ne_wHi : x0 ≠ wHi := by have := (Row.mem_toFinset.mp hw0_a).2.1; omega
          have hsub2 : ({x0, wHi} : Finset Nat) ⊆ W := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> [exact Finset.min'_mem W hW_ne; exact hwHi_W]
          exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hmin_ne_wHi, hcard2])).symm
        have hz_pair : x0 + wHi = z := by
          have hmin_ne_wHi : x0 ≠ wHi := by have := (Row.mem_toFinset.mp hw0_a).2.1; omega
          rw [← hsum, hW_eq_pair, Finset.sum_pair hmin_ne_wHi]
        have hx0_le : x0 ≤ M / 2 := by have := (Row.mem_toFinset.mp hw0_a).2.1; omega
        have hx0_nd : x0 ∉ dHalf := ((hA_iff_dh x0 (hrow_half_a x0 hw0_a)).mp (Finset.mem_inter.mp (Finset.min'_mem W hW_ne)).2).2
        have hL_spec := takeLeftIn_spec ra M dHalf 1 (le_of_eq hcut_eq.symm)
        have hx0_in_L : x0 ∈ takeLeftIn ra M dHalf (M / 2) 1 := by
          have hL_ne : takeLeftIn ra M dHalf (M / 2) 1 ≠ [] := by
            intro he; have := (hL_spec.2.2.2 x0 hw0_a hx0_le hx0_nd).1 (by rw [he]; simp); simp [he] at this
          obtain ⟨x, xs, hx_eq⟩ := List.exists_cons_of_ne_nil hL_ne
          have hxs_nil : xs = [] := by
            have := hL_spec.2.1; rw [hx_eq] at this; simpa using this
          subst hxs_nil
          have hx_in := hL_spec.2.2.1 x (by rw [hx_eq]; simp)
          by_cases hxeq : x = x0
          · rw [hx_eq, hxeq]; simp
          · exfalso
            have hx_lt_x0 : x < x0 := by
              by_contra hge
              have hx_gt : x0 < x := by omega
              have hx_A : x ∈ A := (hA_iff_dh x (hrow_half_a x hx_in.1)).mpr
                ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hx_in.1⟩, hx_in.2.2⟩
              have hx_in_W : x ∈ W := Finset.mem_inter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.min'_mem W hW_ne)).1).1; omega,
                                     by have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hwHi_W).1).2; omega⟩, hx_A⟩
              rw [hW_eq_pair] at hx_in_W; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_W
              omega
            have hx0_nL : x0 ∉ takeLeftIn ra M dHalf (M / 2) 1 := by rw [hx_eq]; simp [Ne.symm hxeq]
            exact hx0_nL ((hL_spec.2.2.2 x0 hw0_a hx0_le hx0_nd).2 x (by rw [hx_eq]; simp) hx_lt_x0)
        cases hL_eq : takeLeftIn ra M dHalf (M / 2) 1 with
        | nil => rw [hL_eq] at hx0_in_L; simp at hx0_in_L
        | cons x xs =>
          have hxs_nil : xs = [] := by
            have := hL_spec.2.1; rw [hL_eq] at this; simpa using this
          subst hxs_nil
          rw [hL_eq] at hx0_in_L hmid_list
          have hxeq : x = x0 := (List.mem_singleton.mp hx0_in_L).symm
          subst hxeq
          simp only [List.all_eq_true, List.mem_range] at hmid_list
          have hdy_lt : wHi - (M / 2 + 1) < M - x0 - M / 2 := by omega
          have hms := hmid_list (wHi - (M / 2 + 1)) hdy_lt
          have hy_eq : M / 2 + 1 + (wHi - (M / 2 + 1)) = wHi := by omega
          rw [hy_eq, hz_pair] at hms
          have hcond : inRowsAt rows M wHi = true ∧ inRowsAt rows M z = true := by
            simp only [inRowsAt_iff]
            exact ⟨hA_sub (Finset.mem_inter.mp hwHi_W).2, (Finset.mem_sdiff.mp hzDel).1⟩
          rw [if_pos hcond] at hms
          exact List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using hms)
  exact le_trans (Finset.card_le_card hDel_sub) (List.toFinset_card_le dAll)

/-- Ultra-fast checkpoint chain verifier using `PrefTree` + `checkExactDelAt`! -/
def checkCoverChainFastDel (rows : List Row) (frows : List FastRow) (split jMax cur hi : Nat) :
    List (Nat × List Nat × List Nat) → Bool
  | [] => decide (hi < cur)
  | (M, dHalf, dAll) :: rest =>
    if cur ≤ hi then
      let uc := exactUnionCardFast frows M
      let dDel := dAll.length
      let lb := uc - dDel
      if decide (M ≤ cur) && decide (dDel ≤ uc) && decide (11 * cur < 20 * lb) &&
          checkExactDelAt rows split jMax M dHalf dAll then
        let reach := (20 * lb - 1) / 11
        checkCoverChainFastDel rows frows split jMax (reach + 1) hi rest
      else false
    else true

/-- **Main Fast Pure-Lean Covering Theorem with Exact `O(1)` Deletion Certificates!** -/
theorem checkCoverChainFastDel_sound {rows : List Row} {disc : List (Nat × Nat)}
    {split jMax : Nat} {frows : List FastRow}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true)
    (hfr : checkFastRows rows frows = true)
    (cps : List (Nat × List Nat × List Nat)) :
    ∀ cur hi,
      checkCoverChainFastDel rows frows split jMax cur hi cps = true →
      ∀ N, cur ≤ N → N ≤ hi →
        ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
          (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  induction cps with
  | nil =>
    intro cur hi hc N h1 h2
    simp only [checkCoverChainFastDel, decide_eq_true_eq] at hc; omega
  | cons entry rest ih =>
    obtain ⟨M, dHalf, dAll⟩ := entry
    intro cur hi hc N h1 h2
    unfold checkCoverChainFastDel at hc
    rw [if_pos (le_trans h1 h2)] at hc
    dsimp only at hc
    split_ifs at hc with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hMcur, hdle⟩, h11⟩, hdel_ok⟩ := hcond
    set uc := exactUnionCardFast frows M
    set lb := uc - dAll.length
    set reach := (20 * lb - 1) / 11
    by_cases hNre : N ≤ reach
    · have huc_eq : uc = (unionRows rows M).card := by
        rw [show uc = exactUnionCardFast frows M from rfl,
            exactUnionCardFast_eq_exactUnionCard hlen_d hv hplen hdisc hfr]
        exact exactUnionCard_eq_foldl hlen_d hv hplen hdisc
      set T := unionRows rows M; set A := greedySet T
      have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv M hx)).1
      obtain ⟨hA_sub, hA_csf, _⟩ := greedySet_props hTpos
      have hdel_le : (T \ A).card ≤ dAll.length := checkExactDelAt_sound hv hpure hplen hjp hd1 hdel_ok
      have hcard_eq : (T \ A).card + A.card = T.card := Finset.card_sdiff_add_card_eq_card hA_sub
      have hlb_le : lb ≤ A.card := by omega
      have h11N : 11 * N < 20 * lb := by
        have hq := Nat.div_mul_le_self (20 * lb - 1) 11
        have hlb_pos : 0 < lb := by omega
        omega
      refine ⟨A, hA_sub.trans ((unionRows_subset_Icc hv M).trans (Finset.Icc_subset_Icc_right (le_trans hMcur h1))),
              hA_csf, ?_⟩
      have hR : (11 : ℝ) * N < 20 * (A.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le h11N (Nat.mul_le_mul_left 20 hlb_le))
      linarith
    · exact ih (reach + 1) hi hc N (by omega) h2

end Erdos867DelFast
