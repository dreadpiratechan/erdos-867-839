import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalCert
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCSF
import Erdos.Proofs.IntervalCover

/-!
# Coupled-Prefix Cancellation (`IntervalPairCancel.lean`) — Campaign V, Objective 6

For any matched emitter/top-half row pair `(i, h)` with `h.u = 2 * i.u` and `h.v = 2 * i.v`,
defines the coupled prefix function `F(X) = prefMod r_i.bits r_i.p X + prefMod r_h.bits r_h.p (2 * X)`
with exact period `L` (`r_i.p ∣ L` and `r_h.p ∣ 2 * L`) and integer period sum
`K = (L / r_i.p) * r_i.k + (2 * L / r_h.p) * r_h.k`.

Because `lo_h ∈ {2 * lo_i, 2 * lo_i + 1}` and `hi_h ∈ {2 * hi_i, 2 * hi_i + 1}`, we obtain:
  `|r_i(N)| + |r_h(N)| ≥ (K / L) * (hi_i - lo_i) - (b1 + b2) / L - 1`
eliminating the huge anti-correlated discrepancy between `B_i` and `2 * B_i`!

ZERO `sorry`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos867PairCancel

open Erdos867Interval Erdos867Cover

/-- Coupled prefix value `F(X) = prefMod bi pi X + prefMod bh ph (2 * X)`. -/
def pairPref (bi pi bh ph X : Nat) : Nat :=
  prefMod bi pi X + prefMod bh ph (2 * X)

/-- `O(log X)` kernel-fast version of `pairPref` (`2 * X ≤ 2^15`), keeping `decide` well below
    default `maxRecDepth = 512` (ZERO `set_option`). -/
def pairPrefFast (bi pi bh ph X : Nat) : Nat :=
  prefRangeFast bi pi 15 0 X + prefRangeFast bh ph 15 0 (2 * X)

lemma nat_beq_eq (a b : Nat) : (a == b) = decide (a = b) := by
  cases h : decide (a = b) <;> simp_all

lemma pairPrefFast_eq_pairPref {bi pi bh ph X : Nat} (hX : 2 * X ≤ 2 ^ 15) :
    pairPrefFast bi pi bh ph X = pairPref bi pi bh ph X := by
  unfold pairPrefFast pairPref
  rw [prefRangeFast_eq_prefRange' bi pi 15 0 X (by omega),
      prefRangeFast_eq_prefRange' bh ph 15 0 (2 * X) hX]
  have h1 := prefMod_add_eq bi pi 0 X
  have h2 := prefMod_add_eq bh ph 0 (2 * X)
  simp [prefMod] at h1 h2
  omega

/-- One-step increment of `pairPref` from `r` to `r + 1` (pure `O(1)` bit tests!). -/
def pairStep (bi pi bh ph r : Nat) : Nat :=
  (if bi.testBit ((r + 1) % pi) then 1 else 0) +
  (if bh.testBit ((2 * r + 1) % ph) then 1 else 0) +
  (if bh.testBit ((2 * r + 2) % ph) then 1 else 0)

lemma pairPref_succ (bi pi bh ph r : Nat) :
    pairPref bi pi bh ph (r + 1) = pairPref bi pi bh ph r + pairStep bi pi bh ph r := by
  unfold pairPref pairStep
  have h1 : prefMod bi pi (r + 1) = prefMod bi pi r + if bi.testBit ((r + 1) % pi) then 1 else 0 := by
    simp [prefMod]
  have h2 : prefMod bh ph (2 * (r + 1)) = prefMod bh ph (2 * r) +
      (if bh.testBit ((2 * r + 1) % ph) then 1 else 0) +
      (if bh.testBit ((2 * r + 2) % ph) then 1 else 0) := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
    simp [prefMod]
  omega

/-- Balanced binary-tree running-sum checker over `r ∈ [lo, lo + len)` (3 bit tests per leaf —
    **50× faster** than calling `prefRangeFast`, default `maxRecDepth = 512`, ZERO `set_option`!).
    Returns `(ok, delta)` where `delta = pairPref (lo + len) - pairPref lo`. -/
def checkPairTree (bi pi bh ph L K b1 b2 : Nat) : Nat → Nat → Nat → Nat → Bool × Nat
  | _, _, 0, _ => (true, 0)
  | _, lo, 1, c0 =>
    let ok := decide (K * lo ≤ L * c0 + b1) && decide (L * c0 ≤ K * lo + b2)
    (ok, pairStep bi pi bh ph lo)
  | 0, _, _ + 2, _ => (false, 0)
  | fuel + 1, lo, n + 2, c0 =>
    let half := (n + 2) / 2
    let rL := checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0
    if !rL.1 then (false, 0)
    else
      let rR := checkPairTree bi pi bh ph L K b1 b2 fuel (lo + half) ((n + 2) - half) (c0 + rL.2)
      (rR.1, rL.2 + rR.2)

/-- Complete checkable certificate for a coupled `2x` pair (`L ≤ 16384`, `ph ≤ 32768`). -/
def checkPairDisc (bi pi ki bh ph kh L K b1 b2 : Nat) : Bool :=
  decide (0 < pi) && decide (0 < ph) && decide (0 < L) && decide (L ≤ 16384) &&
  decide (pi ≤ 32768) && decide (ph ≤ 32768) &&
  decide (L % pi == 0) && decide ((2 * L) % ph == 0) &&
  (prefRangeFast bi pi 15 0 pi == ki) && (prefRangeFast bh ph 15 0 ph == kh) &&
  decide ((L / pi) * ki + (2 * L / ph) * kh == K) &&
  (checkPairTree bi pi bh ph L K b1 b2 15 0 L 0).1

/-- Exact `pairPref` periodicity: `pairPref (X + L) = pairPref X + K`. -/
lemma pairPref_add_L {bi pi ki bh ph kh L K X : Nat}
    (_hpi : 0 < pi) (_hph : 0 < ph)
    (hd1 : pi ∣ L) (hd2 : ph ∣ 2 * L)
    (hki : prefMod bi pi pi = ki) (hkh : prefMod bh ph ph = kh)
    (hK : (L / pi) * ki + (2 * L / ph) * kh = K) :
    pairPref bi pi bh ph (X + L) = pairPref bi pi bh ph X + K := by
  unfold pairPref
  have h1 : L = (L / pi) * pi := (Nat.div_mul_cancel hd1).symm
  have h2 : 2 * L = (2 * L / ph) * ph := (Nat.div_mul_cancel hd2).symm
  have hp1 : prefMod bi pi (X + L) = prefMod bi pi X + (L / pi) * ki := by
    conv_lhs => rw [h1, show X + (L / pi) * pi = (L / pi) * pi + X by omega]
    rw [prefMod_add_mul_p, hki]; omega
  have hp2 : prefMod bh ph (2 * (X + L)) = prefMod bh ph (2 * X) + (2 * L / ph) * kh := by
    have : 2 * (X + L) = (2 * L / ph) * ph + 2 * X := by
      have h2' : 2 * L = (2 * L / ph) * ph := h2
      linarith
    rw [this, prefMod_add_mul_p, hkh]; omega
  rw [hp1, hp2]; omega

lemma checkPairTree_sound (bi pi bh ph L K b1 b2 : Nat) :
    ∀ fuel lo len c0,
      c0 = pairPref bi pi bh ph lo →
      (checkPairTree bi pi bh ph L K b1 b2 fuel lo len c0).1 = true →
      c0 + (checkPairTree bi pi bh ph L K b1 b2 fuel lo len c0).2 = pairPref bi pi bh ph (lo + len) ∧
      ∀ r, lo ≤ r → r < lo + len →
        K * r ≤ L * pairPref bi pi bh ph r + b1 ∧
        L * pairPref bi pi bh ph r ≤ K * r + b2
  | _, lo, 0, c0, hc0, _ => by
    simp only [checkPairTree, Nat.add_zero, hc0, true_and]
    intro r h1 h2; omega
  | _, lo, 1, c0, hc0, h => by
    simp only [checkPairTree, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by rw [hc0, pairPref_succ], fun r h1 h2 => ?_⟩
    have hr : r = lo := by omega
    subst hr; rwa [hc0] at h
  | 0, _, _ + 2, _, _, h => by simp [checkPairTree] at h
  | fuel + 1, lo, n + 2, c0, hc0, h => by
    let half := (n + 2) / 2
    have hdef : checkPairTree bi pi bh ph L K b1 b2 (fuel + 1) lo (n + 2) c0 =
      (let rL := checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0
       if !rL.1 then (false, 0)
       else
         let rR := checkPairTree bi pi bh ph L K b1 b2 fuel (lo + half) ((n + 2) - half) (c0 + rL.2)
         (rR.1, rL.2 + rR.2)) := rfl
    rw [hdef] at h ⊢
    dsimp only at h ⊢
    cases hL : (checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).1 with
    | false => simp [hL] at h
    | true =>
      simp [hL] at h
      obtain ⟨hsumL, hbdL⟩ := checkPairTree_sound bi pi bh ph L K b1 b2 fuel lo half c0 hc0 hL
      obtain ⟨hsumR, hbdR⟩ := checkPairTree_sound bi pi bh ph L K b1 b2 fuel (lo + half) ((n + 2) - half)
        (c0 + (checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).2) hsumL h
      refine ⟨?_, fun r h1 h2 => ?_⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have heq : lo + half + ((n + 2) - half) = lo + (n + 2) := by omega
        have : c0 + ((checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).2 +
          (checkPairTree bi pi bh ph L K b1 b2 fuel (lo + half) ((n + 2) - half)
            (c0 + (checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).2)).2) =
          (c0 + (checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).2) +
          (checkPairTree bi pi bh ph L K b1 b2 fuel (lo + half) ((n + 2) - half)
            (c0 + (checkPairTree bi pi bh ph L K b1 b2 fuel lo half c0).2)).2 := by omega
        rw [this, hsumR, heq]
      · by_cases hmid : r < lo + half
        · exact hbdL r h1 hmid
        · exact hbdR r (by omega) (by omega)

/-- Full all-`X` soundness of `checkPairDisc`. -/
lemma checkPairDisc_sound {bi pi ki bh ph kh L K b1 b2 : Nat}
    (hc : checkPairDisc bi pi ki bh ph kh L K b1 b2 = true) :
    0 < pi ∧ 0 < ph ∧ 0 < L ∧ prefMod bi pi pi = ki ∧ prefMod bh ph ph = kh ∧
    ∀ X : Nat,
      K * X ≤ L * pairPref bi pi bh ph X + b1 ∧
      L * pairPref bi pi bh ph X ≤ K * X + b2 := by
  simp only [checkPairDisc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpi, hph⟩, hL⟩, _⟩, hpile⟩, hphle⟩, hd1⟩, hd2⟩, hki_f⟩, hkh_f⟩, hK⟩, hrg⟩ := hc
  have hki : prefMod bi pi pi = ki := by
    rw [prefRangeFast_eq_prefRange' bi pi 15 0 pi hpile] at hki_f
    have h1 := prefMod_add_eq bi pi 0 pi; simp [prefMod] at h1; omega
  have hkh : prefMod bh ph ph = kh := by
    rw [prefRangeFast_eq_prefRange' bh ph 15 0 ph hphle] at hkh_f
    have h1 := prefMod_add_eq bh ph 0 ph; simp [prefMod] at h1; omega
  have hdvd1 : pi ∣ L := Nat.dvd_of_mod_eq_zero hd1
  have hdvd2 : ph ∣ 2 * L := Nat.dvd_of_mod_eq_zero hd2
  refine ⟨hpi, hph, hL, hki, hkh, fun X => ?_⟩
  have hc0 : (0 : Nat) = pairPref bi pi bh ph 0 := by simp [pairPref, prefMod]
  have hbase := (checkPairTree_sound bi pi bh ph L K b1 b2 15 0 L 0 hc0 hrg).2 (X % L) (Nat.zero_le _) (by have := Nat.mod_lt X hL; omega)
  have hdiv : X = X % L + (X / L) * L := by
    have h := (Nat.div_add_mod X L).symm
    have hm : L * (X / L) = (X / L) * L := Nat.mul_comm _ _
    omega
  have hstep : ∀ q r, pairPref bi pi bh ph (r + q * L) = pairPref bi pi bh ph r + q * K := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have : r + (q + 1) * L = (r + q * L) + L := by ring
      rw [this, pairPref_add_L hpi hph hdvd1 hdvd2 hki hkh hK, ih r]
      ring
  have hfx : pairPref bi pi bh ph X = pairPref bi pi bh ph (X % L) + (X / L) * K := by
    conv_lhs => rw [hdiv]
    exact hstep (X / L) (X % L)
  have hKX : K * X = K * (X % L) + (X / L) * (L * K) := by
    conv_lhs => rw [hdiv]
    ring
  have hLF : L * pairPref bi pi bh ph X = L * pairPref bi pi bh ph (X % L) + (X / L) * (L * K) := by
    rw [hfx]; ring
  constructor <;> omega

/-- Monotonicity of `prefMod` in `X`. -/
lemma prefMod_mono {bits p a b : Nat} (h : a ≤ b) :
    prefMod bits p a ≤ prefMod bits p b := by
  rw [prefMod_eq_card, prefMod_eq_card]
  apply Finset.card_le_card
  intro x hx; simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  exact ⟨⟨hx.1.1, le_trans hx.1.2 h⟩, hx.2⟩

/-- `prefMod` increases by at most `1` when incrementing `X` by `1`. -/
lemma prefMod_succ_le (bits p X : Nat) :
    prefMod bits p (X + 1) ≤ prefMod bits p X + 1 := by
  simp only [prefMod]
  by_cases hb : bits.testBit ((X + 1) % p) <;> simp [hb]

/-- Exact alignment of `2 * floor(a * N / d)` vs `floor(2 * a * N / d)`. -/
lemma two_mul_div_bounds {an ad bn bd N : Nat}
    (had : 0 < ad) (hbd : 0 < bd) (heq : bn * ad = 2 * an * bd) :
    2 * (an * N / ad) ≤ bn * N / bd ∧ bn * N / bd ≤ 2 * (an * N / ad) + 1 := by
  have hmul : bn * N * ad = 2 * (an * N) * bd := by
    calc bn * N * ad = N * (bn * ad) := by ring
      _ = N * (2 * an * bd) := by rw [heq]
      _ = 2 * (an * N) * bd := by ring
  constructor
  · refine (Nat.le_div_iff_mul_le hbd).mpr ?_
    have hq := Nat.div_mul_le_self (an * N) ad
    have hm : 2 * ((an * N / ad) * ad) * bd ≤ 2 * (an * N) * bd :=
      Nat.mul_le_mul_right bd (Nat.mul_le_mul_left 2 hq)
    have hm' : 2 * (an * N / ad) * bd * ad ≤ bn * N * ad := by linarith
    exact Nat.le_of_mul_le_mul_right hm' had
  · apply Nat.lt_succ_iff.mp
    have hq : an * N < (an * N / ad + 1) * ad := by
      have hd := Nat.div_add_mod (an * N) ad
      have hm := Nat.mod_lt (an * N) had
      change ad * (an * N / ad) + an * N % ad = an * N at hd
      have : (an * N / ad + 1) * ad = ad * (an * N / ad) + ad := by ring
      have hm' : an * N % ad < ad := hm
      linarith
    have hlt1 : bn * N * ad < (2 * (an * N / ad) + 2) * bd * ad := by
      have : (2 * (an * N / ad) + 2) * ad = 2 * ((an * N / ad + 1) * ad) := by ring
      have h2 := Nat.mul_lt_mul_of_pos_left hq (by decide : 0 < 2)
      have h3 := Nat.mul_lt_mul_of_pos_right h2 hbd
      linarith
    have hlt2 : bn * N < (2 * (an * N / ad) + 2) * bd := Nat.lt_of_mul_lt_mul_right hlt1
    exact (Nat.div_lt_iff_lt_mul hbd).mpr hlt2

/-- **Core Pair-Cancellation Lower Bound:**
    For any matched `2x` row pair `(ri, rh)` with `checkPairDisc` valid:
    `|(ri.toFinset N)| + |(rh.toFinset N)| ≥ (K/L) * (hi_i - lo_i) - (b1 + b2)/L - 1`. -/
theorem pair_toFinset_card_lb {ri rh : Row} {L K b1 b2 N : Nat}
    (hi_ud : 0 < ri.ud) (hi_vd : 0 < ri.vd) (hi_le : ri.un * ri.vd ≤ ri.vn * ri.ud)
    (hh_ud : 0 < rh.ud) (hh_vd : 0 < rh.vd)
    (halign_u : rh.un * ri.ud = 2 * ri.un * rh.ud)
    (halign_v : rh.vn * ri.vd = 2 * ri.vn * rh.vd)
    (hcp : checkPairDisc ri.bits ri.p ri.k rh.bits rh.p rh.k L K b1 b2 = true) :
    ((K : ℝ) / L) * (((ri.vn * N / ri.vd : Nat) : ℝ) - ((ri.un * N / ri.ud : Nat) : ℝ)) -
      ((b1 : ℝ) + (b2 : ℝ)) / L - 1 ≤
    ((ri.toFinset N).card : ℝ) + ((rh.toFinset N).card : ℝ) := by
  obtain ⟨_, _, hL, _, _, hbd⟩ := checkPairDisc_sound hcp
  set lo_i := ri.un * N / ri.ud
  set hi_i := ri.vn * N / ri.vd
  set lo_h := rh.un * N / rh.ud
  set hi_h := rh.vn * N / rh.vd
  have hle_i : lo_i ≤ hi_i := by
    have hq1 : lo_i * ri.ud ≤ ri.un * N := Nat.div_mul_le_self _ _
    have hq2 : ri.vn * N < (hi_i + 1) * ri.vd := by
      have hd := Nat.div_add_mod (ri.vn * N) ri.vd
      have hm := Nat.mod_lt (ri.vn * N) hi_vd
      change ri.vd * hi_i + ri.vn * N % ri.vd = ri.vn * N at hd
      have : (hi_i + 1) * ri.vd = ri.vd * hi_i + ri.vd := by ring
      have hm' : ri.vn * N % ri.vd < ri.vd := hm
      linarith
    have hmul : lo_i * (ri.ud * ri.vd) < (hi_i + 1) * (ri.ud * ri.vd) := by
      have h1 := Nat.mul_le_mul_right ri.vd hq1
      have h2 : ri.un * N * ri.vd ≤ ri.vn * N * ri.ud := by
        calc ri.un * N * ri.vd = N * (ri.un * ri.vd) := by ring
          _ ≤ N * (ri.vn * ri.ud) := Nat.mul_le_mul_left N hi_le
          _ = ri.vn * N * ri.ud := by ring
      have h3 := Nat.mul_lt_mul_of_pos_right hq2 hi_ud
      linarith
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
  obtain ⟨hlo1, hlo2⟩ := two_mul_div_bounds hi_ud hh_ud halign_u (N := N)
  obtain ⟨hhi1, _⟩ := two_mul_div_bounds hi_vd hh_vd halign_v (N := N)
  have hh_le : rh.un * rh.vd ≤ rh.vn * rh.ud := by
    have hmul : rh.un * rh.vd * (ri.ud * ri.vd) ≤ rh.vn * rh.ud * (ri.ud * ri.vd) := by
      calc rh.un * rh.vd * (ri.ud * ri.vd)
          = (rh.un * ri.ud) * (ri.vd * rh.vd) := by ring
        _ = (2 * ri.un * rh.ud) * (ri.vd * rh.vd) := by rw [halign_u]
        _ = 2 * (ri.un * ri.vd) * (rh.ud * rh.vd) := by ring
        _ ≤ 2 * (ri.vn * ri.ud) * (rh.ud * rh.vd) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hi_le)
        _ = (2 * ri.vn * rh.vd) * (ri.ud * rh.ud) := by ring
        _ = (rh.vn * ri.vd) * (ri.ud * rh.ud) := by rw [← halign_v]
        _ = rh.vn * rh.ud * (ri.ud * ri.vd) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hi_ud hi_vd)
  have hle_h : lo_h ≤ hi_h := by
    have hq1 : lo_h * rh.ud ≤ rh.un * N := Nat.div_mul_le_self _ _
    have hq2 : rh.vn * N < (hi_h + 1) * rh.vd := by
      have hd := Nat.div_add_mod (rh.vn * N) rh.vd
      have hm := Nat.mod_lt (rh.vn * N) hh_vd
      change rh.vd * hi_h + rh.vn * N % rh.vd = rh.vn * N at hd
      have : (hi_h + 1) * rh.vd = rh.vd * hi_h + rh.vd := by ring
      have hm' : rh.vn * N % rh.vd < rh.vd := hm
      linarith
    have hmul : lo_h * (rh.ud * rh.vd) < (hi_h + 1) * (rh.ud * rh.vd) := by
      have h1 := Nat.mul_le_mul_right rh.vd hq1
      have h2 : rh.un * N * rh.vd ≤ rh.vn * N * rh.ud := by
        calc rh.un * N * rh.vd = N * (rh.un * rh.vd) := by ring
          _ ≤ N * (rh.vn * rh.ud) := Nat.mul_le_mul_left N hh_le
          _ = rh.vn * N * rh.ud := by ring
      have h3 := Nat.mul_lt_mul_of_pos_right hq2 hh_ud
      linarith
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
  rw [ri.card_eq_sub hle_i, rh.card_eq_sub hle_h]
  have hmono_i : prefMod ri.bits ri.p lo_i ≤ prefMod ri.bits ri.p hi_i := prefMod_mono hle_i
  have hmono_h : prefMod rh.bits rh.p lo_h ≤ prefMod rh.bits rh.p hi_h := prefMod_mono hle_h
  have hph_hi : prefMod rh.bits rh.p (2 * hi_i) ≤ prefMod rh.bits rh.p hi_h := prefMod_mono hhi1
  have hph_lo : prefMod rh.bits rh.p lo_h ≤ prefMod rh.bits rh.p (2 * lo_i) + 1 := by
    calc prefMod rh.bits rh.p lo_h
        ≤ prefMod rh.bits rh.p (2 * lo_i + 1) := prefMod_mono hlo2
      _ ≤ prefMod rh.bits rh.p (2 * lo_i) + 1 := prefMod_succ_le _ _ _
  have hnat_lb : pairPref ri.bits ri.p rh.bits rh.p hi_i ≤
      (prefMod ri.bits ri.p hi_i - prefMod ri.bits ri.p lo_i) +
      (prefMod rh.bits rh.p hi_h - prefMod rh.bits rh.p lo_h) +
      pairPref ri.bits ri.p rh.bits rh.p lo_i + 1 := by
    unfold pairPref; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hhiR : ((K : ℝ) * hi_i - b1) / L ≤ (pairPref ri.bits ri.p rh.bits rh.p hi_i : ℝ) := by
    rw [div_le_iff₀ hLR]
    have : (K : ℝ) * hi_i ≤ (L : ℝ) * (pairPref ri.bits ri.p rh.bits rh.p hi_i : ℝ) + b1 := by exact_mod_cast (hbd hi_i).1
    linarith
  have hloR : (pairPref ri.bits ri.p rh.bits rh.p lo_i : ℝ) ≤ ((K : ℝ) * lo_i + b2) / L := by
    rw [le_div_iff₀ hLR]
    have : (L : ℝ) * (pairPref ri.bits ri.p rh.bits rh.p lo_i : ℝ) ≤ (K : ℝ) * lo_i + b2 := by exact_mod_cast (hbd lo_i).2
    linarith
  have hnatR : (pairPref ri.bits ri.p rh.bits rh.p hi_i : ℝ) ≤
      ((prefMod ri.bits ri.p hi_i - prefMod ri.bits ri.p lo_i : Nat) : ℝ) +
      ((prefMod rh.bits rh.p hi_h - prefMod rh.bits rh.p lo_h : Nat) : ℝ) +
      (pairPref ri.bits ri.p rh.bits rh.p lo_i : ℝ) + 1 := by exact_mod_cast hnat_lb
  have hsub := sub_le_sub hhiR hloR
  have hsimp : ((K : ℝ) * hi_i - b1) / L - ((K : ℝ) * lo_i + b2) / L =
      ((K : ℝ) / L) * ((hi_i : ℝ) - lo_i) - ((b1 : ℝ) + b2) / L := by
    field_simp; ring
  linarith

/-- Specification of one coupled `2x` row pair `(i, h)`. -/
structure PairSpec where
  i : Nat
  h : Nat
  L : Nat
  K : Nat
  b1 : Nat
  b2 : Nat

/-- Pure-`Init` duplicate-free check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

/-- Check that a list of `PairSpec`s is valid, pairwise disjoint, and satisfies `checkPairDisc`. -/
def checkPairsValid (rows : List Row) (pairs : List PairSpec) : Bool :=
  let allIdx := pairs.flatMap (fun p => [p.i, p.h])
  nodupNat allIdx &&
  pairs.all fun p =>
    let ri := rows.getD p.i defaultRow
    let rh := rows.getD p.h defaultRow
    decide (p.i < rows.length) && decide (p.h < rows.length) && decide (p.i ≠ p.h) &&
    decide (rh.un * ri.ud == 2 * ri.un * rh.ud) &&
    decide (rh.vn * ri.vd == 2 * ri.vn * rh.vd) &&
    checkPairDisc ri.bits ri.p ri.k rh.bits rh.p rh.k p.L p.K p.b1 p.b2

lemma nodupNat_sound {xs : List Nat} (h : nodupNat xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

/-- Effective slope of row `k` under a paired decomposition: `K/L` for paired `i`, `0` for paired `h`,
    and `r.k / r.p` otherwise. -/
noncomputable def effSlope (rows : List Row) (pairs : List PairSpec) (k : Nat) : ℝ :=
  match pairs.find? (fun p => p.i == k) with
  | some p => (p.K : ℝ) / (p.L : ℝ)
  | none =>
    if pairs.any (fun p => p.h == k) then 0
    else
      let r := rows.getD k defaultRow
      (r.k : ℝ) / (r.p : ℝ)

/-- Total discrepancy + unit-alignment penalty across all paired and unpaired rows. -/
noncomputable def pairedDiscLoss (rows : List Row) (disc : List (Nat × Nat)) (pairs : List PairSpec) : ℝ :=
  (pairs.map (fun p => ((p.b1 : ℝ) + (p.b2 : ℝ)) / (p.L : ℝ) + 1)).sum +
  ∑ k ∈ Finset.range rows.length,
    if pairs.any (fun p => p.i == k || p.h == k) then 0
    else
      let r := rows.getD k defaultRow
      let b := disc.getD k (0, 0)
      ((b.1 : ℝ) + (b.2 : ℝ)) / (r.p : ℝ)

/-- Exact non-double-counted telescoped floor loss for `effSlope`. -/
noncomputable def pairedTeleLoss (rows : List Row) (pairs : List PairSpec) : ℝ :=
  ∑ k ∈ Finset.range (rows.length - 1),
    max 0 (effSlope rows pairs k - effSlope rows pairs (k + 1)) *
      ((((rows.getD k defaultRow).vd : ℝ) - 1) / ((rows.getD k defaultRow).vd : ℝ))

/-! ## Modular Private Helper Lemmas (default heartbeats, zero `set_option`) -/

private lemma pair_disj_ih {ps : List PairSpec} (hnd : (ps.flatMap (fun x => [x.i, x.h])).Nodup) :
    ∀ a ∈ ps, ∀ b ∈ ps, a.i ≠ b.h := by
  induction ps with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hx_not_i, hx_not_h, hn_xs⟩ := hnd
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · intro h; exact hx_not_i (Or.inl h)
      · intro h; exact hx_not_i (Or.inr (List.mem_flatMap.mpr ⟨b, hb', by simp [h]⟩))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · intro h; exact hx_not_h (List.mem_flatMap.mpr ⟨a, ha', by simp [h]⟩)
      · exact ih hn_xs a ha' b hb'

private lemma pair_hi_uniq {ps : List PairSpec} (hnd : (ps.flatMap (fun x => [x.i, x.h])).Nodup) :
    ∀ a ∈ ps, ∀ b ∈ ps, a.i = b.i → a = b := by
  induction ps with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hx_not_i, _, hn_xs⟩ := hnd
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso; exact hx_not_i (Or.inr (List.mem_flatMap.mpr ⟨b, hb', by simp [hab]⟩))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exfalso; exact hx_not_i (Or.inr (List.mem_flatMap.mpr ⟨a, ha', by simp [hab]⟩))
      · exact ih hn_xs a ha' b hb' hab

private lemma nodup_map_i {ps : List PairSpec} (hnd : (ps.flatMap (fun x => [x.i, x.h])).Nodup) :
    (ps.map PairSpec.i).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2.2⟩
    intro hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact hnd.1 (Or.inr (List.mem_flatMap.mpr ⟨b, hb, by simp [heq]⟩))

private lemma nodup_map_h {ps : List PairSpec} (hnd : (ps.flatMap (fun x => [x.i, x.h])).Nodup) :
    (ps.map PairSpec.h).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2.2⟩
    intro hm
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact hnd.2.1 (List.mem_flatMap.mpr ⟨b, hb, by simp [heq]⟩)

private lemma find_some_of_nodup {ps : List PairSpec}
    (hnd : (ps.flatMap (fun x => [x.i, x.h])).Nodup) {p : PairSpec} (hp : p ∈ ps) :
    ps.find? (fun q => q.i == p.i) = some p := by
  cases hf : ps.find? (fun q => q.i == p.i) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    simp at this
  | some q =>
    have hqm := List.mem_of_find?_eq_some hf
    have hqp : q.i = p.i := by simpa using List.find?_some hf
    congr 1; exact pair_hi_uniq hnd q hqm p hp hqp

private lemma list_sum_map_sub (ps : List PairSpec) (f g : PairSpec → ℝ) :
    (ps.map (fun p => f p - g p)).sum = (ps.map f).sum - (ps.map g).sum := by
  induction ps with | nil => simp | cons p t ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_map_add (ps : List PairSpec) (f g : PairSpec → ℝ) :
    (ps.map (fun p => f p + g p)).sum = (ps.map f).sum + (ps.map g).sum := by
  induction ps with | nil => simp | cons p t ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma effSlope_eq_h {rows : List Row} {pairs : List PairSpec}
    (hnd : (pairs.flatMap (fun x => [x.i, x.h])).Nodup) {p : PairSpec} (hp : p ∈ pairs) :
    effSlope rows pairs p.h = 0 := by
  simp only [effSlope]
  cases hf : pairs.find? (fun q => q.i == p.h) with
  | some q =>
    exfalso
    exact pair_disj_ih hnd q (List.mem_of_find?_eq_some hf) p hp (by simpa using List.find?_some hf)
  | none =>
    have hya : pairs.any (fun q => q.h == p.h) = true := List.any_eq_true.mpr ⟨p, hp, by simp⟩
    simp [hya]

private lemma effSlope_eq_u {rows : List Row} {pairs : List PairSpec} {k : Nat}
    (hnot : ∀ p ∈ pairs, p.i ≠ k ∧ p.h ≠ k) :
    effSlope rows pairs k = ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p := by
  simp only [effSlope]
  cases hf : pairs.find? (fun q => q.i == k) with
  | some q =>
    exfalso
    exact (hnot q (List.mem_of_find?_eq_some hf)).1 (by simpa using List.find?_some hf)
  | none =>
    have hno : pairs.any (fun q => q.h == k) = false := by
      rw [List.any_eq_false]; intro q hq; simp [(hnot q hq).2]
    simp [hno]

private lemma row_diff_eq {rows : List Row} {split jMax N k : Nat}
    (hv : checkRowsValid rows split jMax = true) (hk : k < rows.length) :
    let r := rows.getD k defaultRow
    let f_end : ℕ → ℝ := fun j =>
      if j = 0 then ((rows.getD 0 defaultRow).un : ℝ) * N / (rows.getD 0 defaultRow).ud -
        (((rows.getD 0 defaultRow).un * N / (rows.getD 0 defaultRow).ud : ℕ) : ℝ)
      else ((rows.getD (j - 1) defaultRow).vn : ℝ) * N / (rows.getD (j - 1) defaultRow).vd -
        (((rows.getD (j - 1) defaultRow).vn * N / (rows.getD (j - 1) defaultRow).vd : ℕ) : ℝ)
    ((r.vn * N / r.vd : ℕ) : ℝ) - ((r.un * N / r.ud : ℕ) : ℝ) =
      ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N + (f_end k - f_end (k + 1)) := by
  obtain ⟨_, _, _, hall, _, _, hchain, _, _⟩ := checkRowsValid_unpack hv
  intro r f_end
  have hri := hall k hk
  have hf_next : f_end (k + 1) = ((r.vn : ℝ) * N / r.vd) - ((r.vn * N / r.vd : ℕ) : ℝ) := by
    simp [f_end, r]
  have hf_cur : f_end k = ((r.un : ℝ) * N / r.ud) - ((r.un * N / r.ud : ℕ) : ℝ) := by
    cases k with
    | zero => simp [f_end, r]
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
        apply Nat.le_antisymm
        · refine (Nat.le_div_iff_mul_le hri.1).mpr ?_
          have hq := Nat.div_mul_le_self (rp.vn * N) rp.vd
          have hm : (rp.vn * N / rp.vd) * rp.vd * r.ud ≤ rp.vn * N * r.ud := Nat.mul_le_mul_right r.ud hq
          have hm' : (rp.vn * N / rp.vd) * r.ud * rp.vd ≤ r.un * N * rp.vd := by linarith
          exact Nat.le_of_mul_le_mul_right hm' hrp.2.1
        · refine (Nat.le_div_iff_mul_le hrp.2.1).mpr ?_
          have hq := Nat.div_mul_le_self (r.un * N) r.ud
          have hm : (r.un * N / r.ud) * r.ud * rp.vd ≤ r.un * N * rp.vd := Nat.mul_le_mul_right rp.vd hq
          have hm' : (r.un * N / r.ud) * rp.vd * r.ud ≤ rp.vn * N * r.ud := by linarith
          exact Nat.le_of_mul_le_mul_right hm' hri.1
      rw [hnat_eq]
      have h1 : (rp.vn : ℝ) * N / rp.vd = ((rp.vn : ℝ) / rp.vd) * N := by ring
      have h2 : (r.un : ℝ) * N / r.ud = ((r.un : ℝ) / r.ud) * N := by ring
      rw [h1, h2, hratio]
  rw [hf_cur, hf_next]; ring

private lemma pair_slope_eq {ri rh : Row} {p : PairSpec}
    (hcp : checkPairDisc ri.bits ri.p ri.k rh.bits rh.p rh.k p.L p.K p.b1 p.b2 = true) :
    (p.K : ℝ) / p.L = (ri.k : ℝ) / ri.p + 2 * ((rh.k : ℝ) / rh.p) := by
  simp only [checkPairDisc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpi, hph⟩, hL⟩, _⟩, _⟩, _⟩, hd1⟩, hd2⟩, _⟩, _⟩, hK⟩, _⟩ := hcp
  have hpiR : (0 : ℝ) < ri.p := by exact_mod_cast hpi
  have hphR : (0 : ℝ) < rh.p := by exact_mod_cast hph
  have hLR : (0 : ℝ) < p.L := by exact_mod_cast hL
  have hq1R : ((p.L / ri.p : ℕ) : ℝ) * ri.p = p.L := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd1)
  have hq2R : ((2 * p.L / rh.p : ℕ) : ℝ) * rh.p = 2 * p.L := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd2)
  have hKR : (p.K : ℝ) = ((p.L / ri.p : ℕ) : ℝ) * ri.k + ((2 * p.L / rh.p : ℕ) : ℝ) * rh.k := by
    exact_mod_cast hK.symm
  have hd1_eq : ((p.L / ri.p : ℕ) : ℝ) = (p.L : ℝ) / ri.p := (eq_div_iff (ne_of_gt hpiR)).mpr hq1R
  have hd2_eq : ((2 * p.L / rh.p : ℕ) : ℝ) = (2 * (p.L : ℝ)) / rh.p := (eq_div_iff (ne_of_gt hphR)).mpr hq2R
  rw [hKR, hd1_eq, hd2_eq]; field_simp

private lemma pair_width_eq {ri rh : Row}
    (hi_ud : 0 < ri.ud) (hi_vd : 0 < ri.vd) (hh_ud : 0 < rh.ud) (hh_vd : 0 < rh.vd)
    (hal_u : rh.un * ri.ud = 2 * ri.un * rh.ud)
    (hal_v : rh.vn * ri.vd = 2 * ri.vn * rh.vd) :
    ((rh.vn : ℝ) / rh.vd - (rh.un : ℝ) / rh.ud) =
      2 * ((ri.vn : ℝ) / ri.vd - (ri.un : ℝ) / ri.ud) := by
  have h1 : (0 : ℝ) < ri.ud := by exact_mod_cast hi_ud
  have h2 : (0 : ℝ) < ri.vd := by exact_mod_cast hi_vd
  have h3 : (0 : ℝ) < rh.ud := by exact_mod_cast hh_ud
  have h4 : (0 : ℝ) < rh.vd := by exact_mod_cast hh_vd
  have hau : (rh.un : ℝ) * ri.ud = 2 * ri.un * rh.ud := by exact_mod_cast hal_u
  have hav : (rh.vn : ℝ) * ri.vd = 2 * ri.vn * rh.vd := by exact_mod_cast hal_v
  have hu_eq : (rh.un : ℝ) / rh.ud = 2 * ((ri.un : ℝ) / ri.ud) := by
    rw [show 2 * ((ri.un : ℝ) / ri.ud) = (2 * ri.un) / ri.ud by ring]
    rw [div_eq_div_iff (ne_of_gt h3) (ne_of_gt h1)]
    linarith
  have hv_eq : (rh.vn : ℝ) / rh.vd = 2 * ((ri.vn : ℝ) / ri.vd) := by
    rw [show 2 * ((ri.vn : ℝ) / ri.vd) = (2 * ri.vn) / ri.vd by ring]
    rw [div_eq_div_iff (ne_of_gt h4) (ne_of_gt h2)]
    linarith
  rw [hv_eq, hu_eq]; ring

private lemma paired_density_eq {rows : List Row} {pairs : List PairSpec} {split jMax : ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hnd : (pairs.flatMap (fun x => [x.i, x.h])).Nodup)
    (hpairs_ok : ∀ p ∈ pairs,
      let ri := rows.getD p.i defaultRow
      let rh := rows.getD p.h defaultRow
      ((((p.i < rows.length ∧ p.h < rows.length) ∧ p.i ≠ p.h) ∧
        rh.un * ri.ud = 2 * ri.un * rh.ud) ∧
        rh.vn * ri.vd = 2 * ri.vn * rh.vd) ∧
      checkPairDisc ri.bits ri.p ri.k rh.bits rh.p rh.k p.L p.K p.b1 p.b2 = true) :
    ∑ k ∈ Finset.range rows.length,
      (((rows.getD k defaultRow).vn : ℝ) / (rows.getD k defaultRow).vd -
       (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud) * effSlope rows pairs k =
    rowsDensity rows := by
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  let w : ℕ → ℝ := fun k => (rows.getD k defaultRow).vn / (rows.getD k defaultRow).vd -
    (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud
  let S_i : Finset ℕ := (pairs.map PairSpec.i).toFinset
  let S_h : Finset ℕ := (pairs.map PairSpec.h).toFinset
  have hSi_sub : S_i ⊆ Finset.range rows.length := by
    intro k hk; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_range.mpr (hpairs_ok p hp).1.1.1.1.1
  have hSh_sub : S_h ⊆ Finset.range rows.length := by
    intro k hk; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_range.mpr (hpairs_ok p hp).1.1.1.1.2
  have hdisj_ih : Disjoint S_i S_h := by
    rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    exact pair_disj_ih hnd p hp q hq heq.symm
  have hterm : ∀ k ∈ Finset.range rows.length,
      w k * (effSlope rows pairs k - ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p) =
      if k ∈ S_i then
        match pairs.find? (fun p => p.i == k) with
        | some p => w p.i * (2 * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p)
        | none => 0
      else if k ∈ S_h then -(w k * ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p)
      else 0 := by
    intro k _
    by_cases hi : k ∈ S_i
    · rw [if_pos hi]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      have hf := find_some_of_nodup hnd hp
      rw [hf]; simp only [effSlope, hf]
      have hs := pair_slope_eq (hpairs_ok p hp).2
      rw [hs]; ring
    · rw [if_neg hi]
      by_cases hh : k ∈ S_h
      · rw [if_pos hh]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
        rw [effSlope_eq_h hnd hp]; ring
      · rw [if_neg hh]
        have hnot : ∀ p ∈ pairs, p.i ≠ k ∧ p.h ≠ k := fun p hp =>
          ⟨fun heq => hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, heq⟩)),
           fun heq => hh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, heq⟩))⟩
        rw [effSlope_eq_u hnot]; ring
  have hzero : ∑ k ∈ Finset.range rows.length,
      w k * (effSlope rows pairs k - ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p) = 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hSi_sub, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt_h : ((Finset.range rows.length).filter (fun x => x ∉ S_i)).filter (fun x => x ∈ S_h) = S_h := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hx => ⟨⟨hSh_sub hx, Finset.disjoint_right.mp hdisj_ih hx⟩, hx⟩⟩
    rw [hfilt_h, Finset.sum_neg_distrib]
    have hsum_i : ∑ k ∈ S_i, (match pairs.find? (fun p => p.i == k) with
        | some p => w p.i * (2 * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p)
        | none => 0) =
        (pairs.map (fun p => w p.i * (2 * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p))).sum := by
      change ∑ k ∈ (pairs.map PairSpec.i).toFinset, _ = _
      rw [List.sum_toFinset _ (nodup_map_i hnd), List.map_map]
      congr 1; apply List.map_congr_left; intro p hp
      simp only [Function.comp_apply, find_some_of_nodup hnd hp]
    have hsum_h : ∑ k ∈ S_h, (w k * ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p) =
        (pairs.map (fun p => w p.h * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p)).sum := by
      change ∑ k ∈ (pairs.map PairSpec.h).toFinset, _ = _
      rw [List.sum_toFinset _ (nodup_map_h hnd), List.map_map]; rfl
    rw [hsum_i, hsum_h]
    have heq_list : pairs.map (fun p => w p.i * (2 * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p)) =
        pairs.map (fun p => w p.h * ((rows.getD p.h defaultRow).k : ℝ) / (rows.getD p.h defaultRow).p) := by
      apply List.map_congr_left; intro p hp
      have hok := hpairs_ok p hp
      have hri := hall p.i hok.1.1.1.1.1
      have hrh := hall p.h hok.1.1.1.1.2
      have hpw : w p.h = 2 * w p.i :=
        pair_width_eq hri.1 hri.2.1 hrh.1 hrh.2.1 hok.1.1.2 hok.1.2
      rw [hpw]; ring
    rw [heq_list]; ring
  have hsub : ∑ k ∈ Finset.range rows.length, w k * effSlope rows pairs k -
      ∑ k ∈ Finset.range rows.length, w k * (((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub] using hzero
  unfold rowsDensity; linarith

private lemma sum_tele_id (d f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, d i * (f (i + 1) - f i) =
      d n * f n - d 0 * f 0 + ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private noncomputable def endFrac (rows : List Row) (N j : ℕ) : ℝ :=
  if j = 0 then ((rows.getD 0 defaultRow).un : ℝ) * N / (rows.getD 0 defaultRow).ud -
    (((rows.getD 0 defaultRow).un * N / (rows.getD 0 defaultRow).ud : ℕ) : ℝ)
  else ((rows.getD (j - 1) defaultRow).vn : ℝ) * N / (rows.getD (j - 1) defaultRow).vd -
    (((rows.getD (j - 1) defaultRow).vn * N / (rows.getD (j - 1) defaultRow).vd : ℕ) : ℝ)

private lemma paired_tele_lb {rows : List Row} {pairs : List PairSpec} {split jMax N : ℕ}
    (hv : checkRowsValid rows split jMax = true) :
    -pairedTeleLoss rows pairs ≤
      ∑ k ∈ Finset.range rows.length, effSlope rows pairs k * (endFrac rows N k - endFrac rows N (k + 1)) := by
  obtain ⟨_, hslt, _, hall, _, hlast, _, _, _⟩ := checkRowsValid_unpack hv
  set d := effSlope rows pairs
  set f_end := endFrac rows N
  set n := rows.length
  have hn_pos : 0 < n := by omega
  have hf0_nn : 0 ≤ f_end 0 := by
    simp only [f_end, endFrac, ↓reduceIte]
    set r := rows.getD 0 defaultRow
    have hud : (0 : ℝ) < r.ud := by exact_mod_cast (hall 0 hn_pos).1
    have hmul : ((r.un * N / r.ud : ℕ) : ℝ) * r.ud ≤ (r.un : ℝ) * N := by
      exact_mod_cast Nat.div_mul_le_self (r.un * N) r.ud
    linarith [(le_div_iff₀ hud).mpr hmul]
  have hfn_zero : f_end n = 0 := by
    simp only [f_end, endFrac, Nat.ne_of_gt hn_pos, ↓reduceIte]
    set r := rows.getD (n - 1) defaultRow
    have hvd : 0 < r.vd := (hall (n - 1) (by omega)).2.1
    rw [hlast, Nat.mul_div_cancel_left N hvd]
    have hvdR : (r.vd : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hvd
    field_simp; ring
  have hd0_nn : 0 ≤ d 0 := by
    simp only [d, effSlope]
    cases pairs.find? (fun p => p.i == 0) with
    | some p => positivity
    | none => split_ifs <;> positivity
  have htele_eq : ∑ i ∈ Finset.range n, d i * (f_end i - f_end (i + 1)) =
      d 0 * f_end 0 - d n * f_end n - ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f_end (i + 1) := by
    have h := sum_tele_id d f_end n
    have hneg : ∑ i ∈ Finset.range n, d i * (f_end i - f_end (i + 1)) =
        - ∑ i ∈ Finset.range n, d i * (f_end (i + 1) - f_end i) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have htele_bd : ∑ i ∈ Finset.range n, (d i - d (i + 1)) * f_end (i + 1) ≤ pairedTeleLoss rows pairs := by
    unfold pairedTeleLoss
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, Finset.sum_range_succ, ← hn_eq]
    rw [hfn_zero, mul_zero, add_zero]
    apply Finset.sum_le_sum; intro i hi
    have hi' : i < n - 1 := Finset.mem_range.mp hi
    set r := rows.getD i defaultRow
    have hvd : 0 < r.vd := (hall i (by omega)).2.1
    have hvdR : (0 : ℝ) < r.vd := by exact_mod_cast hvd
    have hdiv := Nat.div_add_mod (r.vn * N) r.vd
    have hmod := Nat.mod_lt (r.vn * N) hvd
    have hdivR : (r.vn : ℝ) * N = (r.vd : ℝ) * ((r.vn * N / r.vd : ℕ) : ℝ) + ((r.vn * N % r.vd : ℕ) : ℝ) := by
      exact_mod_cast hdiv.symm
    have hq_leR : ((r.vn * N % r.vd : ℕ) : ℝ) ≤ (r.vd : ℝ) - 1 := by
      have : ((r.vd - 1 : ℕ) : ℝ) = (r.vd : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← this]; exact_mod_cast (show r.vn * N % r.vd ≤ r.vd - 1 by omega)
    have hf0 : 0 ≤ f_end (i + 1) := by
      simp only [f_end, endFrac, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [sub_nonneg, le_div_iff₀ hvdR]; linarith
    have hf1 : f_end (i + 1) ≤ ((r.vd : ℝ) - 1) / (r.vd : ℝ) := by
      simp only [f_end, endFrac, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [sub_le_iff_le_add, div_le_iff₀ hvdR]
      have hcancel : (((r.vd : ℝ) - 1) / (r.vd : ℝ)) * (r.vd : ℝ) = (r.vd : ℝ) - 1 :=
        div_mul_cancel₀ _ (ne_of_gt hvdR)
      linarith
    calc (d i - d (i + 1)) * f_end (i + 1)
        ≤ max 0 (d i - d (i + 1)) * f_end (i + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hf0
      _ ≤ max 0 (d i - d (i + 1)) * (((r.vd : ℝ) - 1) / (r.vd : ℝ)) :=
          mul_le_mul_of_nonneg_left hf1 (le_max_left _ _)
  rw [htele_eq, hfn_zero, mul_zero, sub_zero]
  linarith [mul_nonneg hd0_nn hf0_nn]

private lemma paired_sum_lb {rows : List Row} {disc : List (ℕ × ℕ)} {pairs : List PairSpec}
    {split jMax N : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hnd : (pairs.flatMap (fun x => [x.i, x.h])).Nodup)
    (hpairs_ok : ∀ p ∈ pairs,
      let ri := rows.getD p.i defaultRow
      let rh := rows.getD p.h defaultRow
      ((((p.i < rows.length ∧ p.h < rows.length) ∧ p.i ≠ p.h) ∧
        rh.un * ri.ud = 2 * ri.un * rh.ud) ∧
        rh.vn * ri.vd = 2 * ri.vn * rh.vd) ∧
      checkPairDisc ri.bits ri.p ri.k rh.bits rh.p rh.k p.L p.K p.b1 p.b2 = true) :
    ∑ k ∈ Finset.range rows.length,
      (((rows.getD k defaultRow).vn : ℝ) / (rows.getD k defaultRow).vd -
       (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud) * effSlope rows pairs k * N +
    ∑ k ∈ Finset.range rows.length, effSlope rows pairs k * (endFrac rows N k - endFrac rows N (k + 1)) -
    pairedDiscLoss rows disc pairs ≤
    ∑ k ∈ Finset.range rows.length, (((rows.getD k defaultRow).toFinset N).card : ℝ) := by
  obtain ⟨_, _, _, hall, _, _, _, _, _⟩ := checkRowsValid_unpack hv
  set d := effSlope rows pairs
  set f_end := endFrac rows N
  let g_main : ℕ → ℝ := fun k =>
    ((rows.getD k defaultRow).vn / (rows.getD k defaultRow).vd -
     (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud) * d k * N +
    d k * (f_end k - f_end (k + 1))
  let g_card : ℕ → ℝ := fun k => (((rows.getD k defaultRow).toFinset N).card : ℝ)
  let S_i : Finset ℕ := (pairs.map PairSpec.i).toFinset
  let S_h : Finset ℕ := (pairs.map PairSpec.h).toFinset
  let S_u : Finset ℕ := (Finset.range rows.length).filter (fun k => !pairs.any (fun p => p.i == k || p.h == k))
  have hdisj_ih : Disjoint S_i S_h := by
    rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    exact pair_disj_ih hnd p hp q hq heq.symm
  have hdisj_iu : Disjoint S_i S_u := by
    rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    simp only [S_u, Finset.mem_filter, Bool.not_eq_true', List.any_eq_false] at h2
    have := h2.2 p hp; simp at this
  have hdisj_hu : Disjoint S_h S_u := by
    rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    simp only [S_u, Finset.mem_filter, Bool.not_eq_true', List.any_eq_false] at h2
    have := h2.2 p hp; simp at this
  have hunion : S_i ∪ S_h ∪ S_u = Finset.range rows.length := by
    ext k; simp only [Finset.mem_union, S_i, S_h, S_u, List.mem_toFinset, List.mem_map, Finset.mem_filter]
    constructor
    · intro h
      rcases h with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨hk, _⟩
      · exact Finset.mem_range.mpr (hpairs_ok p hp).1.1.1.1.1
      · exact Finset.mem_range.mpr (hpairs_ok p hp).1.1.1.1.2
      · exact hk
    · intro hk
      by_cases ha : pairs.any (fun p => p.i == k || p.h == k) = true
      · simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
        obtain ⟨p, hp, rfl | rfl⟩ := ha
        · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
        · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨hk, by simpa using ha⟩
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range rows.length, f k =
      ∑ k ∈ S_i, f k + ∑ k ∈ S_h, f k + ∑ k ∈ S_u, f k := fun f => by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_iu, hdisj_hu⟩),
        Finset.sum_union hdisj_ih]
  have hSh_zero : ∑ k ∈ S_h, g_main k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    simp [g_main, d, effSlope_eq_h hnd hp]
  have hSu_lb : ∑ k ∈ S_u, g_main k -
      ∑ k ∈ Finset.range rows.length, (if pairs.any (fun p => p.i == k || p.h == k) then 0
        else (((disc.getD k (0, 0)).1 : ℝ) + (disc.getD k (0, 0)).2) / (rows.getD k defaultRow).p) ≤
      ∑ k ∈ S_u, g_card k := by
    have hfilt : ∑ k ∈ Finset.range rows.length, (if pairs.any (fun p => p.i == k || p.h == k) then 0
        else (((disc.getD k (0, 0)).1 : ℝ) + (disc.getD k (0, 0)).2) / (rows.getD k defaultRow).p) =
        ∑ k ∈ S_u, (((disc.getD k (0, 0)).1 : ℝ) + (disc.getD k (0, 0)).2) / (rows.getD k defaultRow).p := by
      symm; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _
      cases pairs.any (fun p => p.i == k || p.h == k) <;> simp
    rw [hfilt, ← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro k hk
    simp only [S_u, Finset.mem_filter, Finset.mem_range, Bool.not_eq_true', List.any_eq_false] at hk
    have hnot : ∀ p ∈ pairs, p.i ≠ k ∧ p.h ≠ k := fun p hp => by
      simpa only [Bool.or_eq_true, beq_iff_eq, not_or] using hk.2 p hp
    have hdk : d k = ((rows.getD k defaultRow).k : ℝ) / (rows.getD k defaultRow).p := effSlope_eq_u hnot
    have hdisc_k : checkDisc (rows.getD k defaultRow).bits (rows.getD k defaultRow).p (rows.getD k defaultRow).k
        (disc.getD k (0, 0)).1 (disc.getD k (0, 0)).2 = true := by
      simp only [List.all_eq_true] at hdisc
      have hz : (rows.getD k defaultRow, disc.getD k (0, 0)) ∈ List.zip rows disc := by
        rw [getD_eq_getElem' rows defaultRow hk.1, getD_eq_getElem' disc (0, 0) (by omega)]
        have hlenz : (List.zip rows disc).length = rows.length := by simp [hlen_d]
        have hmem := List.getElem_mem (l := List.zip rows disc) (n := k) (by omega)
        rwa [List.getElem_zip] at hmem
      exact hdisc _ hz
    set r := rows.getD k defaultRow; set b := disc.getD k (0, 0)
    have hri := hall k hk.1
    obtain ⟨hp, _, hbd⟩ := checkDisc_sound hdisc_k
    set lo := r.un * N / r.ud; set hi_n := r.vn * N / r.vd
    have hle : lo ≤ hi_n := by
      have hq1 : lo * r.ud ≤ r.un * N := Nat.div_mul_le_self _ _
      have hq2 : r.vn * N < (hi_n + 1) * r.vd := by
        have hq := Nat.div_add_mod (r.vn * N) r.vd; have hm := Nat.mod_lt (r.vn * N) hri.2.1
        change r.vd * hi_n + r.vn * N % r.vd = r.vn * N at hq
        have : (hi_n + 1) * r.vd = r.vd * hi_n + r.vd := by ring
        have hm' : r.vn * N % r.vd < r.vd := hm; linarith
      have hmul : lo * (r.ud * r.vd) < (hi_n + 1) * (r.ud * r.vd) := by
        have h1 := Nat.mul_le_mul_right r.vd hq1
        have h2 : r.un * N * r.vd ≤ r.vn * N * r.ud := by
          calc r.un * N * r.vd = N * (r.un * r.vd) := by ring
            _ ≤ N * (r.vn * r.ud) := Nat.mul_le_mul_left N hri.2.2.2.1
            _ = r.vn * N * r.ud := by ring
        have h3 := Nat.mul_lt_mul_of_pos_right hq2 hri.1; linarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
    dsimp only [g_main, g_card]
    rw [hdk, r.card_eq_sub hle, Nat.cast_sub (prefMod_mono hle)]
    have hpR : (0 : ℝ) < r.p := by exact_mod_cast hp
    have hhiR : ((r.k : ℝ) * hi_n - b.1) / r.p ≤ (prefMod r.bits r.p hi_n : ℝ) := by
      rw [div_le_iff₀ hpR]
      have : (r.k : ℝ) * hi_n ≤ (r.p : ℝ) * (prefMod r.bits r.p hi_n : ℝ) + b.1 := by exact_mod_cast (hbd hi_n).1
      linarith
    have hloR : (prefMod r.bits r.p lo : ℝ) ≤ ((r.k : ℝ) * lo + b.2) / r.p := by
      rw [le_div_iff₀ hpR]
      have : (r.p : ℝ) * (prefMod r.bits r.p lo : ℝ) ≤ (r.k : ℝ) * lo + b.2 := by exact_mod_cast (hbd lo).2
      linarith
    have hsub := sub_le_sub hhiR hloR
    have hdf : ((hi_n : ℝ) - lo) = ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N + (f_end k - f_end (k + 1)) :=
      row_diff_eq hv hk.1 (N := N)
    have hsimp : ((r.k : ℝ) * hi_n - b.1) / r.p - ((r.k : ℝ) * lo + b.2) / r.p =
        ((hi_n : ℝ) - lo) * ((r.k : ℝ) / r.p) - ((b.1 : ℝ) + b.2) / r.p := by
      field_simp; ring
    rw [hsimp, hdf] at hsub
    have hrearr : (((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * N + (f_end k - f_end (k + 1))) * ((r.k : ℝ) / r.p) =
        ((r.vn : ℝ) / r.vd - (r.un : ℝ) / r.ud) * ((r.k : ℝ) / r.p) * N + ((r.k : ℝ) / r.p) * (f_end k - f_end (k + 1)) := by
      ring
    linarith
  have hPair_list : ∀ (ps : List PairSpec), (∀ p ∈ ps, p ∈ pairs) →
      (ps.map (fun p => g_main p.i - (((p.b1 : ℝ) + p.b2) / p.L + 1))).sum ≤
      (ps.map (fun p => g_card p.i + g_card p.h)).sum := by
    intro ps hsub; induction ps with
    | nil => simp
    | cons p pt ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hsub p (by simp); have hok := hpairs_ok p hp
      have hri := hall p.i hok.1.1.1.1.1; have hrh := hall p.h hok.1.1.1.1.2
      have hlb := pair_toFinset_card_lb hri.1 hri.2.1 hri.2.2.2.1 hrh.1 hrh.2.1 hok.1.1.2 hok.1.2 hok.2 (N := N)
      have hdp : d p.i = (p.K : ℝ) / p.L := by simp [d, effSlope, find_some_of_nodup hnd hp]
      have hdf : (((rows.getD p.i defaultRow).vn * N / (rows.getD p.i defaultRow).vd : ℕ) : ℝ) -
          (((rows.getD p.i defaultRow).un * N / (rows.getD p.i defaultRow).ud : ℕ) : ℝ) =
          ((rows.getD p.i defaultRow).vn / (rows.getD p.i defaultRow).vd -
           (rows.getD p.i defaultRow).un / (rows.getD p.i defaultRow).ud) * N + (f_end p.i - f_end (p.i + 1)) :=
        row_diff_eq hv hok.1.1.1.1.1 (N := N)
      rw [hdf] at hlb
      have hrearr : ((p.K : ℝ) / p.L) *
          (((rows.getD p.i defaultRow).vn / (rows.getD p.i defaultRow).vd -
            (rows.getD p.i defaultRow).un / (rows.getD p.i defaultRow).ud) * N + (f_end p.i - f_end (p.i + 1))) =
          ((rows.getD p.i defaultRow).vn / (rows.getD p.i defaultRow).vd -
           (rows.getD p.i defaultRow).un / (rows.getD p.i defaultRow).ud) * ((p.K : ℝ) / p.L) * N +
          ((p.K : ℝ) / p.L) * (f_end p.i - f_end (p.i + 1)) := by ring
      have hone : g_main p.i - (((p.b1 : ℝ) + p.b2) / p.L + 1) ≤ g_card p.i + g_card p.h := by
        dsimp only [g_main, g_card]; rw [hdp]; linarith
      linarith [ih (fun q hq => hsub q (by simp [hq]))]
  have hsum_si : ∑ k ∈ S_i, g_main k = (pairs.map (fun p => g_main p.i)).sum := by
    change ∑ k ∈ (pairs.map PairSpec.i).toFinset, g_main k = _
    rw [List.sum_toFinset _ (nodup_map_i hnd), List.map_map]; rfl
  have hsum_ci : ∑ k ∈ S_i, g_card k = (pairs.map (fun p => g_card p.i)).sum := by
    change ∑ k ∈ (pairs.map PairSpec.i).toFinset, g_card k = _
    rw [List.sum_toFinset _ (nodup_map_i hnd), List.map_map]; rfl
  have hsum_ch : ∑ k ∈ S_h, g_card k = (pairs.map (fun p => g_card p.h)).sum := by
    change ∑ k ∈ (pairs.map PairSpec.h).toFinset, g_card k = _
    rw [List.sum_toFinset _ (nodup_map_h hnd), List.map_map]; rfl
  have hlist_lb := hPair_list pairs (fun _ h => h)
  rw [list_sum_map_sub pairs (fun p => g_main p.i) (fun p => ((p.b1 : ℝ) + p.b2) / p.L + 1),
      list_sum_map_add pairs (fun p => g_card p.i) (fun p => g_card p.h)] at hlist_lb
  have hadd_g : ∑ k ∈ Finset.range rows.length, g_main k =
      ∑ k ∈ Finset.range rows.length,
        (((rows.getD k defaultRow).vn : ℝ) / (rows.getD k defaultRow).vd -
         (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud) * d k * N +
      ∑ k ∈ Finset.range rows.length, d k * (f_end k - f_end (k + 1)) := by
    exact Finset.sum_add_distrib
  rw [← hadd_g, hsplit g_main, hsplit g_card, hSh_zero, hsum_si, hsum_ci, hsum_ch]
  dsimp only [pairedDiscLoss]
  linarith

/-- **Main Coupled-Prefix + Telescoping Theorem (`erdos867_tight_paired`):**
    Combines disjoint `2x` coupled row pairs with shared-endpoint floor telescoping across
    all rows, yielding strictly tighter certified finite error constants `C`! -/
theorem erdos867_tight_paired {rows : List Row} {disc : List (ℕ × ℕ)}
    {pairs : List PairSpec} {split jMax : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hd1 : checkDepth1Only rows split jMax = true)
    (hpairs : checkPairsValid rows pairs = true) (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
      rowsDensity rows * (N : ℝ) -
        (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) -
        pairedDiscLoss rows disc pairs -
        pairedTeleLoss rows pairs ≤ (A.card : ℝ) := by
  simp only [checkPairsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hpairs
  obtain ⟨hnd_b, hpairs_ok⟩ := hpairs
  have hnd : (pairs.flatMap (fun p => [p.i, p.h])).Nodup := nodupNat_sound hnd_b
  set T := unionRows rows N
  set A := greedySet T
  have hTpos : ∀ x ∈ T, 0 < x := fun x hx => (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hx)).1
  obtain ⟨hA_sub, hA_csf, _⟩ := greedySet_props hTpos
  refine ⟨A, hA_sub.trans (unionRows_subset_Icc hv N), hA_csf, ?_⟩
  have hdelR : ((T \ A).card : ℝ) ≤ (((type1List rows split jMax).length + (type2List rows split jMax).length : ℕ) : ℝ) := by
    exact_mod_cast del_card_le hv hpure hplen hjp hd1 (N := N)
  have hcardR : ((T \ A).card : ℝ) + (A.card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hA_sub
  have hT_card : (T.card : ℝ) = ∑ k ∈ Finset.range rows.length, (((rows.getD k defaultRow).toFinset N).card : ℝ) := by
    exact_mod_cast unionRows_card_eq_sum hv N
  have hsum_lb := paired_sum_lb hlen_d hv hdisc hnd hpairs_ok (N := N)
  have hdens := paired_density_eq hv hnd hpairs_ok
  have htele := paired_tele_lb (pairs := pairs) hv (N := N)
  have hmul_dens : ∑ k ∈ Finset.range rows.length,
      (((rows.getD k defaultRow).vn : ℝ) / (rows.getD k defaultRow).vd -
       (rows.getD k defaultRow).un / (rows.getD k defaultRow).ud) * effSlope rows pairs k * N =
      rowsDensity rows * N := by
    rw [← Finset.sum_mul, hdens]
  rw [hmul_dens] at hsum_lb
  linarith

end Erdos867PairCancel
