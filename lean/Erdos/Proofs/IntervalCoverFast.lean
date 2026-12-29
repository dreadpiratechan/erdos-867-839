import Mathlib.Data.Real.Basic
import Erdos.Proofs.IntervalCert
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalCover

/-!
# `O(log p)` `PrefTree` Pure-Lean Finite Cover Checker (`IntervalCoverFast.lean`)

Pre-verifies a balanced binary lookup tree `PrefTree` ONCE per row (`p ≤ 2048`), turning
every `prefMod` query inside `checkCoverChain` from `O(p)` kernel steps into **`O(log p) = 11` steps**!

ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos867CoverFast

open Erdos867Interval Erdos867Cover

/-- Balanced binary lookup tree storing `prefMod bits p x` for `x ∈ [0, 2^d)`. -/
inductive PrefTree where
  | leaf (v : Nat) : PrefTree
  | node (l r : PrefTree) : PrefTree

/-- `O(depth)` lookup: traverses MSB-to-LSB for `x < 2^depth`. -/
def lookup : Nat → PrefTree → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node l _, _ => lookup 0 l 0
  | d + 1, .node l r, x =>
    if x < 2 ^ d then lookup d l x else lookup d r (x - 2 ^ d)

/-- Check `t` matches `prefMod bits p` identically on `[lo, lo + 2^d)` (uses `O(log len)` `prefRangeFast`
    so `d ≤ 15` stays far below default `maxRecDepth = 512`, zero `set_option`!). -/
def checkPrefTreeRange (bits p : Nat) : Nat → PrefTree → Nat → Nat → Bool
  | 0, .leaf v, _, acc => decide (v == acc)
  | d + 1, .node l r, lo, acc =>
    let mid := lo + 2 ^ d
    checkPrefTreeRange bits p d l lo acc &&
    checkPrefTreeRange bits p d r mid (acc + prefRangeFast bits p d lo (2 ^ d))
  | _, _, _, _ => false

/-- Check `t` holds exact `prefMod bits p x` for every `0 ≤ x < 2^depth` (starting from `acc = 0`). -/
def checkPrefTree (bits p depth : Nat) (t : PrefTree) : Bool :=
  decide (0 < p) && decide (p ≤ 2 ^ depth) && checkPrefTreeRange bits p depth t 0 0

lemma checkPrefTreeRange_sound (bits p : Nat) :
    ∀ d t lo acc,
      checkPrefTreeRange bits p d t lo acc = true →
      ∀ x, x < 2 ^ d → lookup d t x = acc + prefRange bits p lo x
  | 0, .leaf v, _, acc, h, x, hx => by
    have : x = 0 := by simp at hx; omega
    subst this
    simp only [checkPrefTreeRange, decide_eq_true_eq, beq_iff_eq] at h
    simp [lookup, prefRange, h]
  | 0, .node _ _, _, _, h, _, _ => by simp [checkPrefTreeRange] at h
  | _ + 1, .leaf _, _, _, h, _, _ => by simp [checkPrefTreeRange] at h
  | d + 1, .node l r, lo, acc, h, x, hx => by
    simp only [checkPrefTreeRange, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [lookup]
    by_cases hlt : x < 2 ^ d
    · rw [if_pos hlt]
      exact checkPrefTreeRange_sound bits p d l lo acc h.1 x hlt
    · rw [if_neg hlt]
      have hx' : x - 2 ^ d < 2 ^ d := by omega
      have hfast : prefRangeFast bits p d lo (2 ^ d) = prefRange bits p lo (2 ^ d) :=
        prefRangeFast_eq_prefRange' bits p d lo (2 ^ d) (le_refl _)
      rw [checkPrefTreeRange_sound bits p d r (lo + 2 ^ d) (acc + prefRangeFast bits p d lo (2 ^ d)) h.2 (x - 2 ^ d) hx', hfast]
      have hadd := prefRange_add bits p lo (2 ^ d) (x - 2 ^ d)
      have heq : 2 ^ d + (x - 2 ^ d) = x := by omega
      rw [heq] at hadd
      omega

/-- Exact `O(depth)` replacement for `prefMod bits p M`! -/
def prefModFast (p k depth : Nat) (t : PrefTree) (M : Nat) : Nat :=
  (M / p) * k + lookup depth t (M % p)

lemma prefModFast_eq_prefMod {bits p k depth : Nat} {t : PrefTree} {M : Nat}
    (hpt : checkPrefTree bits p depth t = true) (hk : prefMod bits p p = k) :
    prefModFast p k depth t M = prefMod bits p M := by
  simp only [checkPrefTree, Bool.and_eq_true, decide_eq_true_eq] at hpt
  obtain ⟨⟨hp, hple⟩, hrg⟩ := hpt
  have hxm : M % p < 2 ^ depth := lt_of_lt_of_le (Nat.mod_lt M hp) hple
  unfold prefModFast
  rw [checkPrefTreeRange_sound bits p depth t 0 0 hrg (M % p) hxm, zero_add]
  have hpr : prefRange bits p 0 (M % p) = prefMod bits p (M % p) := by
    have := prefMod_add_eq bits p 0 (M % p)
    simp [prefMod] at this
    exact this.symm
  rw [hpr]
  have hdiv : M = (M / p) * p + (M % p) := by rw [Nat.mul_comm]; exact (Nat.div_add_mod M p).symm
  conv_rhs => rw [hdiv]
  rw [prefMod_add_mul_p, hk]

/-- Metadata row pairing a `Row` with its pre-verified `PrefTree`. -/
structure FastRow where
  row : Row
  depth : Nat
  tree : PrefTree

/-- Field-by-field row equality check (no `BEq Row` instance required). -/
def rowEq (a b : Row) : Bool :=
  (a.un == b.un) && (a.ud == b.ud) && (a.vn == b.vn) && (a.vd == b.vd) &&
  (a.p == b.p) && (a.k == b.k) && (a.bits == b.bits)

lemma rowEq_eq {a b : Row} (h : rowEq a b = true) : a = b := by
  cases a; cases b
  simp only [rowEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

def checkFastRows (rows : List Row) (frows : List FastRow) : Bool :=
  (rows.length == frows.length) &&
  (List.zip rows frows).all fun (r, fr) =>
    rowEq r fr.row && checkPrefTree r.bits r.p fr.depth fr.tree

/-- `O(rows * log p)` exact union cardinality! -/
def exactUnionCardFast (frows : List FastRow) (M : Nat) : Nat :=
  frows.foldl (fun acc fr =>
    let r := fr.row
    let lo := r.un * M / r.ud
    let hi := r.vn * M / r.vd
    if lo ≤ hi then acc + (prefModFast r.p r.k fr.depth fr.tree hi - prefModFast r.p r.k fr.depth fr.tree lo)
    else acc) 0

/-- Exact agreement between `exactUnionCardFast` and `exactUnionCard`. -/
lemma exactUnionCardFast_eq_exactUnionCard {rows : List Row} {disc : List (Nat × Nat)}
    {split jMax M : Nat} {frows : List FastRow}
    (hlen_d : disc.length = rows.length)
    (_hv : checkRowsValid rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hfr : checkFastRows rows frows = true) :
    exactUnionCardFast frows M = exactUnionCard rows M := by
  simp only [checkFastRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hfr
  obtain ⟨hlen_f, hall_f⟩ := hfr
  have hdisc_all := List.all_eq_true.mp hdisc
  have hfold_eq : ∀ (rs : List Row) (fs : List FastRow) (ds : List (Nat × Nat)) (acc : Nat),
      rs.length = fs.length → ds.length = rs.length →
      (∀ x ∈ List.zip rs fs, rowEq x.1 x.2.row = true ∧ checkPrefTree x.1.bits x.1.p x.2.depth x.2.tree = true) →
      (∀ x ∈ List.zip rs ds, checkDisc x.1.bits x.1.p x.1.k x.2.1 x.2.2 = true) →
      (∀ r ∈ rs, r.p ≤ 16384) →
      fs.foldl (fun a fr =>
        let r := fr.row
        let lo := r.un * M / r.ud
        let hi := r.vn * M / r.vd
        if lo ≤ hi then a + (prefModFast r.p r.k fr.depth fr.tree hi - prefModFast r.p r.k fr.depth fr.tree lo)
        else a) acc =
      rs.foldl (fun a r =>
        let lo := r.un * M / r.ud
        let hi := r.vn * M / r.vd
        if lo ≤ hi then a + (prefModSum r.bits r.p r.k hi - prefModSum r.bits r.p r.k lo)
        else a) acc := by
    intro rs
    induction rs with
    | nil =>
      intro fs ds acc hlf _ _ _ _
      cases fs with
      | nil => rfl
      | cons _ _ => simp at hlf
    | cons r rt ih =>
      intro fs ds acc hlf hld hf hd hpl
      cases fs with
      | nil => simp at hlf
      | cons fr ft =>
        cases ds with
        | nil => simp at hld
        | cons d dt =>
          have ⟨hreq, hpt⟩ := hf (r, fr) (by simp)
          have hrr : r = fr.row := rowEq_eq hreq
          subst hrr
          have hdc := hd (fr.row, d) (by simp)
          obtain ⟨hp, hk, _⟩ := checkDisc_sound hdc
          have hple := hpl fr.row (by simp)
          have hhi_eq := (prefModFast_eq_prefMod hpt hk (M := fr.row.vn * M / fr.row.vd)).trans
                         (prefModSum_eq_prefMod hp hple hk (M := fr.row.vn * M / fr.row.vd)).symm
          have hlo_eq := (prefModFast_eq_prefMod hpt hk (M := fr.row.un * M / fr.row.ud)).trans
                         (prefModSum_eq_prefMod hp hple hk (M := fr.row.un * M / fr.row.ud)).symm
          simp only [List.foldl_cons, hhi_eq, hlo_eq]
          exact ih ft dt _ (by simpa using hlf) (by simpa using hld)
            (fun x hx => hf x (by simp [hx]))
            (fun x hx => hd x (by simp [hx]))
            (fun x hx => hpl x (by simp [hx]))
  unfold exactUnionCardFast exactUnionCard
  exact hfold_eq rows frows disc 0 hlen_f hlen_d
    (fun x hx => by simpa [Bool.and_eq_true] using hall_f x hx)
    hdisc_all hplen

/-- Ultra-fast checkpoint chain verifier (`O(rows * log p)` per checkpoint!). -/
def checkCoverChainFast (frows : List FastRow) (dDel cur hi : Nat) : List Nat → Bool
  | [] => decide (hi < cur)
  | M :: rest =>
    if cur ≤ hi then
      let uc := exactUnionCardFast frows M
      let lb := uc - dDel
      if decide (M ≤ cur) && decide (dDel ≤ uc) && decide (11 * cur < 20 * lb) then
        let reach := (20 * lb - 1) / 11
        checkCoverChainFast frows dDel (reach + 1) hi rest
      else false
    else true

/-- **Exact equivalence:** `checkCoverChainFast` agrees with `checkCoverChain`. -/
lemma checkCoverChainFast_eq {rows : List Row} {disc : List (Nat × Nat)}
    {split jMax : Nat} {frows : List FastRow}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hfr : checkFastRows rows frows = true)
    (dDel : Nat) (cps : List Nat) :
    ∀ cur hi, checkCoverChainFast frows dDel cur hi cps = checkCoverChain rows dDel cur hi cps := by
  induction cps with
  | nil => intro cur hi; rfl
  | cons M rest ih =>
    intro cur hi
    unfold checkCoverChainFast checkCoverChain
    by_cases hch : cur ≤ hi
    · simp only [if_pos hch]
      rw [exactUnionCardFast_eq_exactUnionCard hlen_d hv hplen hdisc hfr]
      split_ifs
      · exact ih _ hi
      · rfl
    · simp only [if_neg hch]

/-- **Main Fast Pure-Lean Covering Theorem (`O(rows * log p)` per checkpoint).** -/
theorem checkCoverChainFast_sound {rows : List Row} {disc : List (Nat × Nat)}
    {split jMax : Nat} {frows : List FastRow}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true)
    (hfr : checkFastRows rows frows = true)
    (cps : List Nat) :
    ∀ cur hi,
      checkCoverChainFast frows ((type1List rows split jMax).length + (type2List rows split jMax).length) cur hi cps = true →
      ∀ N, cur ≤ N → N ≤ hi →
        ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
          (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro cur hi hc
  rw [checkCoverChainFast_eq hlen_d hv hplen hdisc hfr] at hc
  exact checkCoverChain_sound hlen_d hv hpure hplen hjp hdisc hd1 cps cur hi hc

end Erdos867CoverFast
