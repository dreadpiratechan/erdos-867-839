import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Erdos.Proofs.IntervalCert
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF

/-!
# Compact `O(rows)` Pure-Lean Finite Covering Certificate (`IntervalCover.lean`)

ZERO `sorry`, ZERO `native_decide`, ZERO `set_option maxRecDepth`, ZERO brute-force sets.

1. **Overlapping-Interval Covering Lemma (`csf_cover_range`):**
   If `A ⊆ Icc 1 M` is `ConsecutiveSumFree` with `20 * A.card > 11 * M`, then the SAME set `A`
   witnesses `20 * f(N) > 11 * N` for ALL `N ∈ [M, (20 * A.card - 1) / 11]`.
2. **`O(rows * log p)` Exact Union Cardinality (`exactUnionCard`):**
   Computes `(unionRows rows M).card` via balanced binary-tree `prefModTree` (pure `Init`,
   depth `≤ 15`, covering `p ≤ 16384`).
3. **Checkpoint-Chain Soundness (`checkCoverChain_sound`):**
   A tiny `List Nat` of integer checkpoints verified by `by decide` proves
   `∀ N ∈ [lo, hi], ∃ A ⊆ Icc 1 N, ConsecutiveSumFree A ∧ (11 / 20 : ℝ) * N < A.card`!
-/

namespace Erdos867Cover

open Erdos867Interval

/-- Pure-`Init` balanced binary-tree prefix count of `x ∈ {1, ..., M}` with `bits.testBit (x % p) = true`.
    For `x` in `[lo + 1, lo + len]`. -/
def prefRangeFast (bits p : Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | _, lo, 1 => if bits.testBit ((lo + 1) % p) then 1 else 0
  | 0, _, _ + 2 => 0
  | fuel + 1, lo, k + 2 =>
    let len := k + 2
    let half := len / 2
    prefRangeFast bits p fuel lo half + prefRangeFast bits p fuel (lo + half) (len - half)

/-- Balanced binary-tree `prefMod` via `O(p / 2)` splitting + exact quotient `M / p * k` in `O(1)`!
    Actually evaluates `prefMod bits p (M % p)` using `NatTree` — zero linear recursion! -/
def prefModSum (bits p k M : Nat) : Nat :=
  (M / p) * k + prefRangeFast bits p 15 0 (M % p)

/-- Exact cardinality of `unionRows rows M` using `O(rows)` quotient-remainder sums! -/
def exactUnionCard (rows : List Row) (M : Nat) : Nat :=
  rows.foldl (fun acc r =>
    let lo := r.un * M / r.ud
    let hi := r.vn * M / r.vd
    if lo ≤ hi then acc + (prefModSum r.bits r.p r.k hi - prefModSum r.bits r.p r.k lo)
    else acc) 0

/-- Check one checkpoint `M`: `M ≤ cur`, `20 * (ucard - dDel) > 11 * M`, and returns next uncovered `N`. -/
def checkCoverChain (rows : List Row) (dDel cur hi : Nat) : List Nat → Bool
  | [] => decide (hi < cur)
  | M :: rest =>
    if cur ≤ hi then
      let uc := exactUnionCard rows M
      let lb := uc - dDel
      if decide (M ≤ cur) && decide (dDel ≤ uc) && decide (11 * cur < 20 * lb) then
        let reach := (20 * lb - 1) / 11
        checkCoverChain rows dDel (reach + 1) hi rest
      else false
    else true

/-- Exact balanced-binary-tree agreement requiring `len ≤ 2 ^ fuel`. -/
lemma prefRangeFast_eq_prefRange' (bits p : Nat) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → prefRangeFast bits p fuel lo len = prefRange bits p lo len
  | _, _, 0, _ => by simp [prefRangeFast, prefRange]
  | _, lo, 1, _ => by simp [prefRangeFast, prefRange]
  | 0, _, k + 2, h => by simp at h
  | fuel + 1, lo, k + 2, h => by
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    have hL : (k + 2) / 2 ≤ 2 ^ fuel := by omega
    have hR : (k + 2) - (k + 2) / 2 ≤ 2 ^ fuel := by omega
    simp only [prefRangeFast]
    rw [prefRangeFast_eq_prefRange' bits p fuel lo ((k + 2) / 2) hL,
        prefRangeFast_eq_prefRange' bits p fuel (lo + (k + 2) / 2) ((k + 2) - (k + 2) / 2) hR,
        ← prefRange_add]
    congr 1; omega

lemma prefModSum_eq_prefMod {bits p k M : Nat} (hp : 0 < p) (hp_le : p ≤ 16384)
    (hk : prefMod bits p p = k) :
    prefModSum bits p k M = prefMod bits p M := by
  unfold prefModSum
  have hlt : M % p ≤ 2 ^ 15 := by
    have := Nat.mod_lt M hp; omega
  rw [prefRangeFast_eq_prefRange' bits p 15 0 (M % p) hlt]
  have hpr : prefRange bits p 0 (M % p) = prefMod bits p (M % p) := by
    have := prefMod_add_eq bits p 0 (M % p)
    simp [prefMod] at this
    exact this.symm
  rw [hpr]
  have hdiv : M = (M / p) * p + (M % p) := by rw [Nat.mul_comm]; exact (Nat.div_add_mod M p).symm
  conv_rhs => rw [hdiv]
  rw [prefMod_add_mul_p, hk]

/-- Overlapping-interval covering lemma: a single CSF witness `A ⊆ Icc 1 M` covers `[M, reach]`. -/
lemma csf_cover_range {A : Finset ℕ} {M N : ℕ}
    (hsub : A ⊆ Finset.Icc 1 M) (hcsf : Erdos867V2.ConsecutiveSumFree A)
    (hMN : M ≤ N) (hbd : 11 * N < 20 * A.card) :
    ∃ A' ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A' ∧
      (11 / 20 : ℝ) * (N : ℝ) < (A'.card : ℝ) := by
  refine ⟨A, hsub.trans (Finset.Icc_subset_Icc_right hMN), hcsf, ?_⟩
  have hR : (11 : ℝ) * (N : ℝ) < (20 : ℝ) * (A.card : ℝ) := by exact_mod_cast hbd
  linarith

/-- Soundness of `exactUnionCard` matching `(unionRows rows M).card`. -/
lemma exactUnionCard_eq_foldl {rows : List Row} {disc : List (ℕ × ℕ)}
    {split jMax M : ℕ} (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true) :
    exactUnionCard rows M = (unionRows rows M).card := by
  rw [unionRows_card_eq_sum hv M]
  unfold exactUnionCard
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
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
  have hrow_eq : ∀ i, i < rows.length →
      let r := rows.getD i defaultRow
      (if r.un * M / r.ud ≤ r.vn * M / r.vd then
        prefModSum r.bits r.p r.k (r.vn * M / r.vd) - prefModSum r.bits r.p r.k (r.un * M / r.ud)
      else 0) = (r.toFinset M).card := by
    intro i hi
    have hri := hall i hi
    obtain ⟨hp, hk, _⟩ := checkDisc_sound (hdisc_i i hi)
    have hple := hplen _ (getD_mem_of_lt rows defaultRow hi)
    have hle : (rows.getD i defaultRow).un * M / (rows.getD i defaultRow).ud ≤
               (rows.getD i defaultRow).vn * M / (rows.getD i defaultRow).vd := by
      set r := rows.getD i defaultRow
      have hq1 : (r.un * M / r.ud) * r.ud ≤ r.un * M := Nat.div_mul_le_self _ _
      have hq2 : r.vn * M < (r.vn * M / r.vd + 1) * r.vd := by
        have hq := Nat.div_add_mod (r.vn * M) r.vd
        have hm := Nat.mod_lt (r.vn * M) hri.2.1
        have : (r.vn * M / r.vd + 1) * r.vd = r.vd * (r.vn * M / r.vd) + r.vd := by ring
        omega
      have hmul : (r.un * M / r.ud) * (r.ud * r.vd) < (r.vn * M / r.vd + 1) * (r.ud * r.vd) := by
        have h1 := Nat.mul_le_mul_right r.vd hq1
        have h2 : r.un * M * r.vd ≤ r.vn * M * r.ud := by
          calc r.un * M * r.vd = M * (r.un * r.vd) := by ring
            _ ≤ M * (r.vn * r.ud) := Nat.mul_le_mul_left _ hri.2.2.2.1
            _ = r.vn * M * r.ud := by ring
        have h3 := Nat.mul_lt_mul_of_pos_right hq2 hri.1
        linarith
      have := Nat.lt_of_mul_lt_mul_right hmul
      omega
    dsimp only
    rw [if_pos hle, prefModSum_eq_prefMod hp hple hk, prefModSum_eq_prefMod hp hple hk,
        ← Row.card_eq_sub hle]
  -- Prove foldl equals sum over range
  have hfold : ∀ (l : List Row) (acc : ℕ),
      l.foldl (fun a r =>
        let lo := r.un * M / r.ud
        let hi := r.vn * M / r.vd
        if lo ≤ hi then a + (prefModSum r.bits r.p r.k hi - prefModSum r.bits r.p r.k lo)
        else a) acc =
      acc + ∑ i ∈ Finset.range l.length,
        let r := l.getD i defaultRow
        (if r.un * M / r.ud ≤ r.vn * M / r.vd then
          prefModSum r.bits r.p r.k (r.vn * M / r.vd) - prefModSum r.bits r.p r.k (r.un * M / r.ud)
        else 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih]
      by_cases hle : r.un * M / r.ud ≤ r.vn * M / r.vd
      · simp only [if_pos hle, List.getD_cons_zero, List.getD_cons_succ]; omega
      · simp only [if_neg hle, List.getD_cons_zero, List.getD_cons_succ]; omega
  rw [hfold rows 0, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  exact hrow_eq i (Finset.mem_range.mp hi)

/-- **Main Checkpoint-Chain Soundness Theorem.** -/
theorem checkCoverChain_sound {rows : List Row} {disc : List (ℕ × ℕ)}
    {split jMax : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true)
    (cps : List ℕ) :
    ∀ cur hi,
      checkCoverChain rows ((type1List rows split jMax).length + (type2List rows split jMax).length) cur hi cps = true →
      ∀ N, cur ≤ N → N ≤ hi →
        ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
          (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  induction cps with
  | nil =>
    intro cur hi hc N h1 h2
    simp only [checkCoverChain, decide_eq_true_eq] at hc
    omega
  | cons M rest ih =>
    intro cur hi hc N h1 h2
    unfold checkCoverChain at hc
    by_cases hch : cur ≤ hi
    · rw [if_pos hch] at hc
      dsimp only at hc
      split_ifs at hc with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hMle, hdle⟩, h11⟩ := hok
      set dDel := (type1List rows split jMax).length + (type2List rows split jMax).length
      set uc := exactUnionCard rows M
      set lb := uc - dDel
      set reach := (20 * lb - 1) / 11
      by_cases hNr : N ≤ reach
      · -- Covered by witness A = greedySet (unionRows rows M)!
        set T := unionRows rows M
        set A := greedySet T
        have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv M hx)).1
        obtain ⟨hA_sub, hA_csf, _⟩ := greedySet_props hTpos
        have hdel : (T \ A).card ≤ dDel := del_card_le hv hpure hplen hjp hd1 (N := M)
        have hcard_eq : (T \ A).card + A.card = T.card := Finset.card_sdiff_add_card_eq_card hA_sub
        have hTcard : T.card = uc := (exactUnionCard_eq_foldl hlen_d hv hplen hdisc).symm
        have hlb_le : lb ≤ A.card := by omega
        have hbd : 11 * N < 20 * A.card := by
          have h11_lb : 11 * reach ≤ 20 * lb - 1 := Nat.mul_div_le _ _
          have hpos_lb : 1 ≤ 20 * lb := by omega
          omega
        exact csf_cover_range (hA_sub.trans (unionRows_subset_Icc hv M)) hA_csf (le_trans hMle h1) hbd
      · exact ih (reach + 1) hi hc N (by omega) h2
    · omega

end Erdos867Cover
