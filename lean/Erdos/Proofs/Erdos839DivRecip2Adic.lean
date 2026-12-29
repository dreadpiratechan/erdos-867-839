import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Erdos.Proofs.IntervalDefs

/-!
# Campaign VI — The `2`-adic Twin `A^{2adic}` (`K = 2, b = 2, R = {1}, L_min = 3`)

Formalizes Lane 5 Round 6 Task F11.1's `2`-adic twin construction directly against
`Erdos839V2.SumOfConsecutiveFree`, proving that the `ln 3 / ln 2` cascade mechanism
is NOT unique to base 3:

- `B_1 = {1}`, `S_1 = 1`.
- For `k ≥ 2`, `M_k = ceil36 (max (k * S_{k-1}) (3600 * (S_{k-1} + 10)))` (`36 | M_k`).
- `L_1 ⊆ [y1, M/3]` with `x % 4 = 2` (`v_2(x) = 1`), `y1 = M/9 + 2`, minus 2 crossing gaps `(y1, y2)` and `(l2, h2)`.
- `L_0 ⊆ [M/3 + 1, M]` with `x % 2 = 1` (`v_2(x) = 0`), minus 2 surgery points `{2*(M/3)-1, M-7}`
  and 6 crossing gaps `(l3, h3)..(l8, h8)`.
- Theorems proved unconditionally:
  1. `a2Seq_pos`, `a2Seq_strictMono`, `a2Seq_socf` (`Erdos839V2.SumOfConsecutiveFree a2Seq`)
  2. `a2_recip_const_gt_118` (`(118 / 100) * log 2 < (3 / 4) * log 3`, via `2^118 < 3^75`)
  3. `a2Seq_recip_ge_log_log`: for every `ε > 0`, eventually
     `((3/4) * log 3 / log 2 - ε) * log (log x) ≤ ∑_{a2Seq n ≤ x} 1 / a2Seq n`
     (`(3/4) * log 3 / log 2 ≈ 1.18872`)
  4. `a2Seq_recip_ge_118_log_log`: explicit corollary `1.18 * log (log x) ≤ ∑ 1 / a2Seq n`

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

namespace Erdos839DivRecip2Adic

open Finset

private def ceil36 (n : ℕ) : ℕ := ((n + 35) / 36) * 36

private lemma ceil36_ge (n : ℕ) : n ≤ ceil36 n := by unfold ceil36; omega
private lemma ceil36_le (n : ℕ) : ceil36 n ≤ n + 35 := by unfold ceil36; omega
private lemma ceil36_dvd (n : ℕ) : 36 ∣ ceil36 n := ⟨(n + 35) / 36, by unfold ceil36; ring⟩

private def nextMod (n r m : ℕ) : ℕ := n + (r + m - n % m) % m
private def prevMod (n r m : ℕ) : ℕ := n - (n + m - r) % m

private lemma nextMod_props (n r m : ℕ) (hm : 1 ≤ m) (hr : r < m) :
    n ≤ nextMod n r m ∧ nextMod n r m ≤ n + m - 1 ∧ (nextMod n r m) % m = r := by
  unfold nextMod
  have hlt1 : n % m < m := Nat.mod_lt n (by omega)
  have hlt2 : (r + m - n % m) % m < m := Nat.mod_lt _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  calc (n + (r + m - n % m) % m) % m
      = (n + (r + m - n % m)) % m := Nat.add_mod_mod _ _ _
    _ = (n % m + (r + m - n % m)) % m := (Nat.mod_add_mod _ _ _).symm
    _ = (r + m) % m := by congr 1; omega
    _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma prevMod_props (n r m : ℕ) (hm : 1 ≤ m) (hr : r < m) (hn : m ≤ n) :
    n - (m - 1) ≤ prevMod n r m ∧ prevMod n r m ≤ n ∧ (prevMod n r m) % m = r := by
  unfold prevMod
  set d := (n + m - r) % m
  have hlt : d < m := Nat.mod_lt _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have h3 : (d + r) % m = n % m := by
    calc (d + r) % m
        = ((n + m - r) + r) % m := Nat.mod_add_mod _ _ _
      _ = (n + m) % m := by congr 1; omega
      _ = n % m := Nat.add_mod_right _ _
  have h4 : ((n - d) % m + (d + r) % m) % m = (n % m + r) % m := by
    calc ((n - d) % m + (d + r) % m) % m
        = ((n - d) + (d + r)) % m := (Nat.add_mod _ _ _).symm
      _ = (n + r) % m := by congr 1; omega
      _ = (n % m + r) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  rw [h3] at h4
  have ha : (n - d) % m < m := Nat.mod_lt _ (by omega)
  have hb : n % m < m := Nat.mod_lt _ (by omega)
  have hadd_cancel : ∀ x y z : ℕ, x < m → y < m → z < m → (x + y) % m = (y + z) % m → x = z := by
    intro x y z hx hy hz heq
    have hxy : (x + y) % m = if x + y < m then x + y else x + y - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hyz : (y + z) % m = if y + z < m then y + z else y + z - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hxy, hyz] at heq
    split_ifs at heq <;> omega
  exact hadd_cancel _ _ _ ha hb hr h4

structure Params2Adic where
  M  : ℕ
  y1 : ℕ
  y2 : ℕ
  l2 : ℕ
  h2 : ℕ
  l3 : ℕ
  h3 : ℕ
  l4 : ℕ
  h4 : ℕ
  l5 : ℕ
  h5 : ℕ
  l6 : ℕ
  h6 : ℕ
  l7 : ℕ
  h7 : ℕ
  l8 : ℕ
  h8 : ℕ

def mkParams2Adic (k S : ℕ) : Params2Adic :=
  let M := ceil36 (max (k * S) (3600 * (S + 10)))
  let y1 := M / 9 + 2
  let y2 := nextMod (y1 + S + 1) 2 4
  let p2 := y1 + y2
  let p3 := p2 + (y2 + 4)
  let p4 := p3 + (y2 + 8)
  let p5 := p4 + (y2 + 12)
  let p6 := p5 + (y2 + 16)
  let p7 := p6 + (y2 + 20)
  let p8 := p7 + (y2 + 24)
  let l2 := prevMod p2 2 4
  let h2 := nextMod (p2 + S + 1) 2 4
  let l3 := prevMod p3 1 2
  let h3 := nextMod (p3 + S + 1) 1 2
  let l4 := prevMod p4 1 2
  let h4 := nextMod (p4 + S + 1) 1 2
  let l5 := prevMod p5 1 2
  let h5 := nextMod (p5 + S + 1) 1 2
  let l6 := prevMod p6 1 2
  let h6 := nextMod (p6 + S + 1) 1 2
  let l7 := prevMod p7 1 2
  let h7 := nextMod (p7 + S + 1) 1 2
  let l8 := prevMod p8 1 2
  let h8 := nextMod (p8 + S + 1) 1 2
  ⟨M, y1, y2, l2, h2, l3, h3, l4, h4, l5, h5, l6, h6, l7, h7, l8, h8⟩

def inL1 (p : Params2Adic) (x : ℕ) : Prop :=
  p.y1 ≤ x ∧ x ≤ p.M / 3 ∧ x % 4 = 2 ∧
  ¬(p.y1 < x ∧ x < p.y2) ∧ ¬(p.l2 < x ∧ x < p.h2)

def inL0 (p : Params2Adic) (x : ℕ) : Prop :=
  p.M / 3 + 1 ≤ x ∧ x ≤ p.M ∧ x % 2 = 1 ∧
  x ≠ 2 * (p.M / 3) - 1 ∧ x ≠ p.M - 7 ∧
  ¬(p.l3 < x ∧ x < p.h3) ∧ ¬(p.l4 < x ∧ x < p.h4) ∧ ¬(p.l5 < x ∧ x < p.h5) ∧
  ¬(p.l6 < x ∧ x < p.h6) ∧ ¬(p.l7 < x ∧ x < p.h7) ∧ ¬(p.l8 < x ∧ x < p.h8)

instance (p : Params2Adic) (x : ℕ) : Decidable (inL1 p x) := by unfold inL1; infer_instance
instance (p : Params2Adic) (x : ℕ) : Decidable (inL0 p x) := by unfold inL0; infer_instance

def blockSet (p : Params2Adic) : Finset ℕ :=
  ((Finset.Icc p.y1 (p.M / 3)).filter (inL1 p)) ∪
  ((Finset.Icc (p.M / 3 + 1) p.M).filter (inL0 p))

def stageState : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | 1 => ({1}, 1)
  | k + 1 =>
    let (P, S) := stageState k
    let B := blockSet (mkParams2Adic (k + 1) S)
    (P ∪ B, S + ∑ x ∈ B, x)

def prefixSet (k : ℕ) : Finset ℕ := (stageState k).1
def prefixSum (k : ℕ) : ℕ := (stageState k).2
def paramsAt (k : ℕ) : Params2Adic := mkParams2Adic k (prefixSum (k - 1))

structure Valid2Adic (p : Params2Adic) (S : ℕ) : Prop where
  hdvd   : 36 ∣ p.M
  hge_s  : 3600 * (S + 10) ≤ p.M
  hS_pos : 1 ≤ S
  hy1_eq : p.y1 = p.M / 9 + 2
  hy2_lo : p.y1 + S < p.y2
  hy2_hi : p.y2 ≤ p.y1 + S + 4
  hy2_m  : p.y2 % 4 = 2
  hl2_lo : p.y1 + p.y2 - 3 ≤ p.l2
  hl2_hi : p.l2 ≤ p.y1 + p.y2
  hl2_m  : p.l2 % 4 = 2
  hh2_lo : p.y1 + p.y2 + S < p.h2
  hh2_hi : p.h2 ≤ p.y1 + p.y2 + S + 4
  hh2_m  : p.h2 % 4 = 2
  hl3_lo : (p.y1 + 2 * p.y2 + 4) - 1 ≤ p.l3
  hl3_hi : p.l3 ≤ p.y1 + 2 * p.y2 + 4
  hl3_m  : p.l3 % 2 = 1
  hh3_lo : (p.y1 + 2 * p.y2 + 4) + S < p.h3
  hh3_hi : p.h3 ≤ (p.y1 + 2 * p.y2 + 4) + S + 2
  hh3_m  : p.h3 % 2 = 1
  hl4_lo : (p.y1 + 3 * p.y2 + 12) - 1 ≤ p.l4
  hl4_hi : p.l4 ≤ p.y1 + 3 * p.y2 + 12
  hl4_m  : p.l4 % 2 = 1
  hh4_lo : (p.y1 + 3 * p.y2 + 12) + S < p.h4
  hh4_hi : p.h4 ≤ (p.y1 + 3 * p.y2 + 12) + S + 2
  hh4_m  : p.h4 % 2 = 1
  hl5_lo : (p.y1 + 4 * p.y2 + 24) - 1 ≤ p.l5
  hl5_hi : p.l5 ≤ p.y1 + 4 * p.y2 + 24
  hl5_m  : p.l5 % 2 = 1
  hh5_lo : (p.y1 + 4 * p.y2 + 24) + S < p.h5
  hh5_hi : p.h5 ≤ (p.y1 + 4 * p.y2 + 24) + S + 2
  hh5_m  : p.h5 % 2 = 1
  hl6_lo : (p.y1 + 5 * p.y2 + 40) - 1 ≤ p.l6
  hl6_hi : p.l6 ≤ p.y1 + 5 * p.y2 + 40
  hl6_m  : p.l6 % 2 = 1
  hh6_lo : (p.y1 + 5 * p.y2 + 40) + S < p.h6
  hh6_hi : p.h6 ≤ (p.y1 + 5 * p.y2 + 40) + S + 2
  hh6_m  : p.h6 % 2 = 1
  hl7_lo : (p.y1 + 6 * p.y2 + 60) - 1 ≤ p.l7
  hl7_hi : p.l7 ≤ p.y1 + 6 * p.y2 + 60
  hl7_m  : p.l7 % 2 = 1
  hh7_lo : (p.y1 + 6 * p.y2 + 60) + S < p.h7
  hh7_hi : p.h7 ≤ (p.y1 + 6 * p.y2 + 60) + S + 2
  hh7_m  : p.h7 % 2 = 1
  hl8_lo : (p.y1 + 7 * p.y2 + 84) - 1 ≤ p.l8
  hl8_hi : p.l8 ≤ p.y1 + 7 * p.y2 + 84
  hl8_m  : p.l8 % 2 = 1
  hh8_lo : (p.y1 + 7 * p.y2 + 84) + S < p.h8
  hh8_hi : p.h8 ≤ (p.y1 + 7 * p.y2 + 84) + S + 2
  hh8_m  : p.h8 % 2 = 1

lemma mkParams2Adic_valid {k S : ℕ} (hS : 1 ≤ S) : Valid2Adic (mkParams2Adic k S) S := by
  let M := ceil36 (max (k * S) (3600 * (S + 10)))
  let y1 := M / 9 + 2
  let y2 := nextMod (y1 + S + 1) 2 4
  let p2 := y1 + y2
  let p3 := p2 + (y2 + 4)
  let p4 := p3 + (y2 + 8)
  let p5 := p4 + (y2 + 12)
  let p6 := p5 + (y2 + 16)
  let p7 := p6 + (y2 + 20)
  let p8 := p7 + (y2 + 24)
  let l2 := prevMod p2 2 4
  let h2 := nextMod (p2 + S + 1) 2 4
  let l3 := prevMod p3 1 2
  let h3 := nextMod (p3 + S + 1) 1 2
  let l4 := prevMod p4 1 2
  let h4 := nextMod (p4 + S + 1) 1 2
  let l5 := prevMod p5 1 2
  let h5 := nextMod (p5 + S + 1) 1 2
  let l6 := prevMod p6 1 2
  let h6 := nextMod (p6 + S + 1) 1 2
  let l7 := prevMod p7 1 2
  let h7 := nextMod (p7 + S + 1) 1 2
  let l8 := prevMod p8 1 2
  let h8 := nextMod (p8 + S + 1) 1 2
  have hdef : mkParams2Adic k S = ⟨M, y1, y2, l2, h2, l3, h3, l4, h4, l5, h5, l6, h6, l7, h7, l8, h8⟩ := rfl
  rw [hdef]
  have h36 : 36 ∣ M := ceil36_dvd _
  have h3600 : 3600 * (S + 10) ≤ M := le_trans (le_max_right _ _) (ceil36_ge _)
  obtain ⟨t, ht⟩ := h36
  have ht_ge : 100 * (S + 10) ≤ t := by omega
  have hy2 := nextMod_props (y1 + S + 1) 2 4 (by norm_num) (by norm_num)
  have hl2 := prevMod_props p2 2 4 (by norm_num) (by norm_num) (by change 4 ≤ y1 + y2; omega)
  have hh2 := nextMod_props (p2 + S + 1) 2 4 (by norm_num) (by norm_num)
  have hl3 := prevMod_props p3 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p2 + (y2 + 4); omega)
  have hh3 := nextMod_props (p3 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hl4 := prevMod_props p4 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p3 + (y2 + 8); omega)
  have hh4 := nextMod_props (p4 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hl5 := prevMod_props p5 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p4 + (y2 + 12); omega)
  have hh5 := nextMod_props (p5 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hl6 := prevMod_props p6 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p5 + (y2 + 16); omega)
  have hh6 := nextMod_props (p6 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hl7 := prevMod_props p7 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p6 + (y2 + 20); omega)
  have hh7 := nextMod_props (p7 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hl8 := prevMod_props p8 1 2 (by norm_num) (by norm_num) (by change 2 ≤ p7 + (y2 + 24); omega)
  have hh8 := nextMod_props (p8 + S + 1) 1 2 (by norm_num) (by norm_num)
  have hp3 : p3 = y1 + 2 * y2 + 4 := by dsimp [p3, p2]; ring
  have hp4 : p4 = y1 + 3 * y2 + 12 := by dsimp [p4, p3, p2]; ring
  have hp5 : p5 = y1 + 4 * y2 + 24 := by dsimp [p5, p4, p3, p2]; ring
  have hp6 : p6 = y1 + 5 * y2 + 40 := by dsimp [p6, p5, p4, p3, p2]; ring
  have hp7 : p7 = y1 + 6 * y2 + 60 := by dsimp [p7, p6, p5, p4, p3, p2]; ring
  have hp8 : p8 = y1 + 7 * y2 + 84 := by dsimp [p8, p7, p6, p5, p4, p3, p2]; ring
  have hy2_hi' : y2 ≤ y1 + S + 4 := by have := hy2.2.1; omega
  have hh2_hi' : h2 ≤ y1 + y2 + S + 4 := by have := hh2.2.1; omega
  have hh3_hi' : h3 ≤ y1 + 2 * y2 + 4 + S + 2 := by have := hh3.2.1; omega
  have hh4_hi' : h4 ≤ y1 + 3 * y2 + 12 + S + 2 := by have := hh4.2.1; omega
  have hh5_hi' : h5 ≤ y1 + 4 * y2 + 24 + S + 2 := by have := hh5.2.1; omega
  have hh6_hi' : h6 ≤ y1 + 5 * y2 + 40 + S + 2 := by have := hh6.2.1; omega
  have hh7_hi' : h7 ≤ y1 + 6 * y2 + 60 + S + 2 := by have := hh7.2.1; omega
  have hh8_hi' : h8 ≤ y1 + 7 * y2 + 84 + S + 2 := by have := hh8.2.1; omega
  exact {
    hdvd := ⟨t, ht⟩, hge_s := h3600, hS_pos := hS, hy1_eq := rfl
    hy2_lo := Nat.lt_of_succ_le hy2.1, hy2_hi := hy2_hi', hy2_m := hy2.2.2
    hl2_lo := hl2.1, hl2_hi := hl2.2.1, hl2_m := hl2.2.2
    hh2_lo := Nat.lt_of_succ_le hh2.1, hh2_hi := hh2_hi', hh2_m := hh2.2.2
    hl3_lo := by rw [← hp3]; exact hl3.1, hl3_hi := by rw [← hp3]; exact hl3.2.1, hl3_m := hl3.2.2
    hh3_lo := by rw [← hp3]; exact Nat.lt_of_succ_le hh3.1, hh3_hi := hh3_hi', hh3_m := hh3.2.2
    hl4_lo := by rw [← hp4]; exact hl4.1, hl4_hi := by rw [← hp4]; exact hl4.2.1, hl4_m := hl4.2.2
    hh4_lo := by rw [← hp4]; exact Nat.lt_of_succ_le hh4.1, hh4_hi := hh4_hi', hh4_m := hh4.2.2
    hl5_lo := by rw [← hp5]; exact hl5.1, hl5_hi := by rw [← hp5]; exact hl5.2.1, hl5_m := hl5.2.2
    hh5_lo := by rw [← hp5]; exact Nat.lt_of_succ_le hh5.1, hh5_hi := hh5_hi', hh5_m := hh5.2.2
    hl6_lo := by rw [← hp6]; exact hl6.1, hl6_hi := by rw [← hp6]; exact hl6.2.1, hl6_m := hl6.2.2
    hh6_lo := by rw [← hp6]; exact Nat.lt_of_succ_le hh6.1, hh6_hi := hh6_hi', hh6_m := hh6.2.2
    hl7_lo := by rw [← hp7]; exact hl7.1, hl7_hi := by rw [← hp7]; exact hl7.2.1, hl7_m := hl7.2.2
    hh7_lo := by rw [← hp7]; exact Nat.lt_of_succ_le hh7.1, hh7_hi := hh7_hi', hh7_m := hh7.2.2
    hl8_lo := by rw [← hp8]; exact hl8.1, hl8_hi := by rw [← hp8]; exact hl8.2.1, hl8_m := hl8.2.2
    hh8_lo := by rw [← hp8]; exact Nat.lt_of_succ_le hh8.1, hh8_hi := hh8_hi', hh8_m := hh8.2.2
  }

lemma mkParams2Adic_M_ge_kS (k S : ℕ) : k * S ≤ (mkParams2Adic k S).M :=
  le_trans (le_max_left _ _) (ceil36_ge _)

lemma valid_sep {p : Params2Adic} {S : ℕ} (h : Valid2Adic p S) :
    S < p.y1 ∧
    p.y2 + 24 < p.l2 ∧ p.l2 < p.h2 ∧ p.h2 + 12 < p.M / 3 ∧
    p.M / 3 + 10 < p.l3 ∧ p.l3 < p.h3 ∧ p.h3 < p.l4 ∧ p.l4 < p.h4 ∧
    p.h4 < p.l5 ∧ p.l5 < p.h5 ∧ p.h5 < 2 * (p.M / 3) - 1 ∧
    2 * (p.M / 3) - 1 < p.l6 ∧ p.l6 < p.h6 ∧ p.h6 < p.l7 ∧ p.l7 < p.h7 ∧
    p.h7 < p.l8 ∧ p.l8 < p.h8 ∧ p.h8 < p.M - 7 ∧
    p.M < (p.y1 + 7 * p.y2 + 84) + (p.y2 + 28) ∧
    p.M / 3 < 3 * p.y1 ∧ p.M < 9 * p.y1 ∧ p.y1 ≤ p.M / 3 := by
  obtain ⟨t, ht⟩ := h.hdvd
  have hge := h.hge_s; have hSp := h.hS_pos; have h1 := h.hy1_eq
  have ht_ge : 100 * (S + 10) ≤ t := by omega
  have h3 := h.hy2_lo; have h4 := h.hy2_hi
  have h5 := h.hl2_lo; have h6 := h.hl2_hi; have h7 := h.hh2_lo; have h8 := h.hh2_hi
  have h9 := h.hl3_lo; have h10 := h.hl3_hi; have h11 := h.hh3_lo; have h12 := h.hh3_hi
  have h13 := h.hl4_lo; have h14 := h.hl4_hi; have h15 := h.hh4_lo; have h16 := h.hh4_hi
  have h17 := h.hl5_lo; have h18 := h.hl5_hi; have h19 := h.hh5_lo; have h20 := h.hh5_hi
  have h21 := h.hl6_lo; have h22 := h.hl6_hi; have h23 := h.hh6_lo; have h24 := h.hh6_hi
  have h25 := h.hl7_lo; have h26 := h.hl7_hi; have h27 := h.hh7_lo; have h28 := h.hh7_hi
  have h29 := h.hl8_lo; have h30 := h.hl8_hi; have h31 := h.hh8_lo; have h32 := h.hh8_hi
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma mem_blockSet_iff {p : Params2Adic} {x : ℕ} :
    x ∈ blockSet p ↔ inL1 p x ∨ inL0 p x := by
  simp only [blockSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => h.elim (fun ⟨_, a⟩ => Or.inl a) (fun ⟨_, a⟩ => Or.inr a),
    fun h => h.elim (fun a => Or.inl ⟨⟨a.1, a.2.1⟩, a⟩) (fun a => Or.inr ⟨⟨a.1, a.2.1⟩, a⟩)⟩

lemma mem_blockSet_bounds {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S) {x : ℕ} (hx : x ∈ blockSet p) :
    p.y1 ≤ x ∧ x ≤ p.M := by
  have hs := valid_sep hv
  rcases mem_blockSet_iff.mp hx with h | h <;> exact ⟨by have := h.1; have := h.2.1; omega, by have := h.1; have := h.2.1; omega⟩

lemma anchors_mem {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S) :
    p.y1 ∈ blockSet p ∧ p.y2 ∈ blockSet p ∧
    p.y2 + 4 ∈ blockSet p ∧ p.y2 + 8 ∈ blockSet p ∧
    p.y2 + 12 ∈ blockSet p ∧ p.y2 + 16 ∈ blockSet p ∧
    p.y2 + 20 ∈ blockSet p ∧ p.y2 + 24 ∈ blockSet p := by
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hSp := hv.hS_pos; have h1 := hv.hy1_eq
  have hy2l := hv.hy2_lo; have hy2h := hv.hy2_hi; have hy2m := hv.hy2_m
  have hs := valid_sep hv
  have mk1 : ∀ x : ℕ, p.y1 ≤ x → x ≤ p.M / 3 → x % 4 = 2 → ¬(p.y1 < x ∧ x < p.y2) → ¬(p.l2 < x ∧ x < p.h2) → x ∈ blockSet p :=
    fun x a b c d e => mem_blockSet_iff.mpr (Or.inl ⟨a, b, c, d, e⟩)
  exact ⟨
    mk1 p.y1 le_rfl (by omega) (by omega) (by omega) (by omega),
    mk1 p.y2 (by omega) (by omega) hy2m (by omega) (by omega),
    mk1 (p.y2 + 4) (by omega) (by omega) (by omega) (by omega) (by omega),
    mk1 (p.y2 + 8) (by omega) (by omega) (by omega) (by omega) (by omega),
    mk1 (p.y2 + 12) (by omega) (by omega) (by omega) (by omega) (by omega),
    mk1 (p.y2 + 16) (by omega) (by omega) (by omega) (by omega) (by omega),
    mk1 (p.y2 + 20) (by omega) (by omega) (by omega) (by omega) (by omega),
    mk1 (p.y2 + 24) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- Every consecutive pair `u < v` inside `blockSet p` satisfies `u + v ∉ blockSet p`. -/
lemma blockSet_pair_not_mem {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S)
    {u v : ℕ} (hu : u ∈ blockSet p) (hvB : v ∈ blockSet p) (huv : u < v)
    (hgap : ∀ x, u < x → x < v → x ∉ blockSet p) :
    u + v ∉ blockSet p := by
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hSp := hv.hS_pos; have h1 := hv.hy1_eq
  have ⟨_, _, _, hh2_12, hM3_10, _, _, _, _, _, _, _, _, _, _, _, _, hh8_M7, _, _, _, _⟩ := valid_sep hv
  rcases mem_blockSet_iff.mp hu with hu1 | hu0
  · rcases mem_blockSet_iff.mp hvB with hv1 | hv0
    · -- Both in `L_1` (`≡ 2 mod 4`): sum is `≡ 0 mod 4` (`∉ L_1 ∪ L_0`!).
      intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
      · have := hu1.2.2.1; have := hv1.2.2.1; have := h.2.2.1; omega
      · have := hu1.2.2.1; have := hv1.2.2.1; have := h.2.2.1; omega
    · -- Boundary `u ∈ L_1, v ∈ L_0`: forced `u = M/3 - 2, v = M/3 + 1`, sum = `2*(M/3) - 1 = s1 ∉ L_0`!
      have hmem_u : p.M / 3 - 2 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inl
        ⟨by omega, by omega, by omega, fun h => by have := hv.hy2_hi; omega, fun h => by omega⟩)
      have hmem_v : p.M / 3 + 1 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
        ⟨by omega, by omega, by omega, by omega, by omega,
         fun h => by omega, fun h => by omega, fun h => by omega,
         fun h => by omega, fun h => by omega, fun h => by omega⟩)
      have hu_eq : u = p.M / 3 - 2 := by
        by_contra hne
        have hlt : u < p.M / 3 - 2 := by have := hu1.2.1; have := hu1.2.2.1; omega
        exact hgap (p.M / 3 - 2) hlt (by have := hv0.1; omega) hmem_u
      have hv_eq : v = p.M / 3 + 1 := by
        by_contra hne
        have hgt : p.M / 3 + 1 < v := by have := hv0.1; omega
        exact hgap (p.M / 3 + 1) (by omega) hgt hmem_v
      intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
      · have := h.2.1; omega
      · exact h.2.2.2.1 (by omega)
  · rcases hvB |> mem_blockSet_iff.mp with hv1 | hv0
    · have := hu0.1; have := hv1.2.1; omega
    · -- Both in `L_0` (`odd`): sum is `even` (`∉ L_0`) and `> M/3` (`∉ L_1`)!
      intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
      · have := hu0.1; have := h.2.1; omega
      · have := hu0.2.2.1; have := hv0.2.2.1; have := h.2.2.1; omega

/-- Every consecutive triple `u < v < w` inside `blockSet p` satisfies `u + v + w ∉ blockSet p`. -/
lemma blockSet_triple_not_mem {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S)
    {u v w : ℕ} (hu : u ∈ blockSet p) (hvB : v ∈ blockSet p) (hw : w ∈ blockSet p)
    (huv : u < v) (hvw : v < w)
    (hgap : ∀ x, u < x → x < w → x ∈ blockSet p → x = v) :
    u + v + w ∉ blockSet p := by
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hSp := hv.hS_pos; have h1 := hv.hy1_eq
  have ⟨_, _, _, hh2_12, hM3_10, _, _, _, _, _, _, _, _, _, _, _, _, hh8_M7, _, hM3y1, _, _⟩ := valid_sep hv
  rcases mem_blockSet_iff.mp hu with hu1 | hu0
  · rcases mem_blockSet_iff.mp hvB with hv1 | hv0
    · rcases mem_blockSet_iff.mp hw with hw1 | hw0
      · -- All 3 in `L_1`: sum `≥ 3 * y1 > M/3` (`∉ L_1`) and even (`∉ L_0`)!
        intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
        · have := hu1.1; have := h.2.1; omega
        · have := hu1.2.2.1; have := hv1.2.2.1; have := hw1.2.2.1; have := h.2.2.1; omega
      · -- `u, v ∈ L_1, w ∈ L_0`: forced `u = M/3 - 6, v = M/3 - 2, w = M/3 + 1`, sum = `M - 7 = s2 ∉ L_0`!
        have hmem_v : p.M / 3 - 2 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inl
          ⟨by omega, by omega, by omega, fun h => by have := hv.hy2_hi; omega, fun h => by omega⟩)
        have hmem_u : p.M / 3 - 6 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inl
          ⟨by omega, by omega, by omega, fun h => by have := hv.hy2_hi; omega, fun h => by omega⟩)
        have hmem_w : p.M / 3 + 1 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
          ⟨by omega, by omega, by omega, by omega, by omega,
           fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega⟩)
        have hv_eq : v = p.M / 3 - 2 := by
          by_contra hne
          have h1' : v < p.M / 3 - 2 := by have := hv1.2.1; have := hv1.2.2.1; omega
          have := hgap (p.M / 3 - 2) (by omega) (by have := hw0.1; omega) hmem_v; omega
        have hu_eq : u = p.M / 3 - 6 := by
          by_contra hne
          have h1' : u < p.M / 3 - 6 := by have := hu1.2.2.1; omega
          have := hgap (p.M / 3 - 6) h1' (by have := hw0.1; omega) hmem_u; omega
        have hw_eq : w = p.M / 3 + 1 := by
          by_contra hne
          have h1' : p.M / 3 + 1 < w := by have := hw0.1; omega
          have := hgap (p.M / 3 + 1) (by omega) h1' hmem_w; omega
        intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
        · have := h.2.1; omega
        · exact h.2.2.2.2.1 (by omega)
    · -- `u ∈ L_1, v, w ∈ L_0`: forced `u = M/3-2, v = M/3+1, w = M/3+3`, sum `= M + 2 > M`!
      rcases mem_blockSet_iff.mp hw with hw1 | hw0
      · have := hv0.1; have := hw1.2.1; omega
      · have hmem_u : p.M / 3 - 2 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inl
          ⟨by omega, by omega, by omega, fun h => by have := hv.hy2_hi; omega, fun h => by omega⟩)
        have hmem_v : p.M / 3 + 1 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
          ⟨by omega, by omega, by omega, by omega, by omega,
           fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega⟩)
        have hmem_w : p.M / 3 + 3 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
          ⟨by omega, by omega, by omega, by omega, by omega,
           fun h => by omega, fun h => by omega, fun h => by omega,
           fun h => by omega, fun h => by omega, fun h => by omega⟩)
        have hu_eq : u = p.M / 3 - 2 := by
          by_contra hne
          have h1' : u < p.M / 3 - 2 := by have := hu1.2.1; have := hu1.2.2.1; omega
          have := hgap (p.M / 3 - 2) h1' (by have := hw0.1; omega) hmem_u
          have := hv0.1; omega
        have hv_eq : v = p.M / 3 + 1 := by
          by_contra hne
          have h1' : p.M / 3 + 1 < v := by have := hv0.1; omega
          have := hgap (p.M / 3 + 1) (by omega) (by omega) hmem_v; omega
        have hw_eq : w = p.M / 3 + 3 := by
          by_contra hne
          have h1' : p.M / 3 + 3 < w := by have := hv0.1; have := hv0.2.2.1; have := hw0.2.2.1; omega
          have := hgap (p.M / 3 + 3) (by omega) h1' hmem_w; omega
        intro hmem; have := (mem_blockSet_bounds hv hmem).2; omega
  · rcases mem_blockSet_iff.mp hvB with hv1 | hv0
    · have := hu0.1; have := hv1.2.1; omega
    · rcases mem_blockSet_iff.mp hw with hw1 | hw0
      · have := hv0.1; have := hw1.2.1; omega
      · intro hmem; have := (mem_blockSet_bounds hv hmem).2; have := hu0.1; have := hv0.1; have := hw0.1; omega

private lemma blockSet_internal_len4_not_mem {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S)
    {IB : Finset ℕ} (hsub : IB ⊆ blockSet p) (hcard : 4 ≤ IB.card)
    (hconsec : ∀ x y z, x ∈ IB → z ∈ IB → x < y → y < z → y ∈ blockSet p → y ∈ IB) :
    ∑ x ∈ IB, x ∉ blockSet p := by
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hSp := hv.hS_pos; have h1 := hv.hy1_eq
  have ⟨_, _, _, hh2_12, hM3_10, _, _, _, _, _, _, _, _, _, _, _, _, hh8_M7, _, hM3y1, _, _⟩ := valid_sep hv
  by_cases hall1 : ∀ x ∈ IB, x ≤ p.M / 3
  · have hsum_gt : p.M / 3 < ∑ x ∈ IB, x := by
      have hge4 : 4 * p.y1 ≤ ∑ x ∈ IB, x :=
        calc 4 * p.y1 ≤ IB.card * p.y1 := Nat.mul_le_mul_right _ hcard
          _ = ∑ _x ∈ IB, p.y1 := by simp
          _ ≤ ∑ x ∈ IB, x := Finset.sum_le_sum fun x hx => (mem_blockSet_bounds hv (hsub hx)).1
      omega
    have heven : (∑ x ∈ IB, x) % 2 = 0 := by
      have hdvd2 : ∀ x ∈ IB, 2 ∣ x := fun x hx => by
        rcases mem_blockSet_iff.mp (hsub hx) with h | h
        · have := h.2.2.1; omega
        · have := hall1 x hx; have := h.1; omega
      exact Nat.dvd_iff_mod_eq_zero.mp (Finset.dvd_sum hdvd2)
    intro hmem; rcases mem_blockSet_iff.mp hmem with h | h
    · have := h.2.1; omega
    · have := h.2.2.1; omega
  · push_neg at hall1
    obtain ⟨x0, hx0, hx0_gt⟩ := hall1
    by_cases hall0 : ∀ x ∈ IB, p.M / 3 + 1 ≤ x
    · have hsum_gt : p.M < ∑ x ∈ IB, x :=
        calc p.M < 4 * (p.M / 3 + 1) := by omega
          _ ≤ IB.card * (p.M / 3 + 1) := Nat.mul_le_mul_right _ hcard
          _ = ∑ _x ∈ IB, (p.M / 3 + 1) := by simp
          _ ≤ ∑ x ∈ IB, x := Finset.sum_le_sum fun x hx => hall0 x hx
      intro hmem; have := (mem_blockSet_bounds hv hmem).2; omega
    · push_neg at hall0
      obtain ⟨x1, hx1, hx1_le⟩ := hall0
      have hmk_L1 : ∀ w, p.M / 3 - 10 ≤ w → w ≤ p.M / 3 → w % 4 = 2 → w ∈ blockSet p := fun w hwl hwh hwm =>
        mem_blockSet_iff.mpr (Or.inl ⟨by omega, hwh, hwm, fun h => by have := hv.hy2_hi; omega, fun h => by omega⟩)
      have hmk_L0_1 : p.M / 3 + 1 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
        ⟨by omega, by omega, by omega, by omega, by omega,
         fun h => by omega, fun h => by omega, fun h => by omega,
         fun h => by omega, fun h => by omega, fun h => by omega⟩)
      have hsum_gt : p.M < ∑ x ∈ IB, x := by
        by_cases hall_ge10 : ∀ x ∈ IB, p.M / 3 - 10 ≤ x
        · calc p.M < 4 * (p.M / 3 - 10) := by omega
            _ ≤ IB.card * (p.M / 3 - 10) := Nat.mul_le_mul_right _ hcard
            _ = ∑ _x ∈ IB, (p.M / 3 - 10) := by simp
            _ ≤ ∑ x ∈ IB, x := Finset.sum_le_sum hall_ge10
        · push_neg at hall_ge10
          obtain ⟨z_lo, hz_lo, hz_lt⟩ := hall_ge10
          have hsub4 : ({p.M / 3 - 10, p.M / 3 - 6, p.M / 3 - 2, p.M / 3 + 1} : Finset ℕ) ⊆ IB := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hconsec z_lo _ x0 hz_lo hx0 (by omega) (by omega) (hmk_L1 _ (by omega) (by omega) (by omega))
            · exact hconsec z_lo _ x0 hz_lo hx0 (by omega) (by omega) (hmk_L1 _ (by omega) (by omega) (by omega))
            · exact hconsec z_lo _ x0 hz_lo hx0 (by omega) (by omega) (hmk_L1 _ (by omega) (by omega) (by omega))
            · by_cases heq : x0 = p.M / 3 + 1
              · rwa [← heq]
              · exact hconsec z_lo _ x0 hz_lo hx0 (by omega) (by omega) hmk_L0_1
          have hsum4 := Finset.sum_le_sum_of_subset (f := fun z => z) hsub4
          rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
              Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
              Finset.sum_pair (by omega)] at hsum4
          dsimp only [id] at hsum4; omega
      intro hmem; have := (mem_blockSet_bounds hv hmem).2; omega

lemma stageState_props (k : ℕ) :
    (∀ x ∈ (stageState k).1, 1 ≤ x) ∧
    (stageState k).2 = ∑ x ∈ (stageState k).1, x ∧
    (1 ≤ k → 1 ≤ (stageState k).2) ∧
    (∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ (stageState k).1).card →
      ∑ x ∈ Finset.Icc m n ∩ (stageState k).1, x ∉ (stageState k).1) := by
  induction k with
  | zero =>
    refine ⟨fun _ h => by simp [stageState] at h, by simp [stageState], fun h => by omega, fun _ _ h => ?_⟩
    simp [stageState] at h
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun x hx => by simp [stageState] at hx; omega, by simp [stageState], by simp [stageState], fun m n h => ?_⟩
      have hcard_le : (Finset.Icc m n ∩ ({1} : Finset ℕ)).card ≤ 1 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
      simp only [stageState] at h; omega
    | succ k' =>
      set P := (stageState (k' + 1)).1
      set S := (stageState (k' + 1)).2
      set p := mkParams2Adic (k' + 2) S
      set B := blockSet p
      obtain ⟨hP_pos, hS_eq, hS_pos_fn, hP_csf⟩ := ih
      have hS_pos : 1 ≤ S := hS_pos_fn (by omega)
      have hv : Valid2Adic p S := mkParams2Adic_valid hS_pos
      have hs := valid_sep hv
      have hP_le_S : ∀ x ∈ P, x ≤ S := fun x hx => by
        rw [hS_eq]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      have hdisj : Disjoint P B := Finset.disjoint_left.mpr fun x hxP hxB => by
        have := hP_le_S x hxP; have := (mem_blockSet_bounds hv hxB).1; have := hs.1; omega
      have hsum_new : S + ∑ x ∈ B, x = ∑ x ∈ P ∪ B, x := by rw [hS_eq, Finset.sum_union hdisj]
      have hpos_new : ∀ x ∈ P ∪ B, 1 ≤ x := fun x hx =>
        (Finset.mem_union.mp hx).elim (hP_pos x) (fun hxB => by
          have := (mem_blockSet_bounds hv hxB).1; have := hs.1; omega)
      have hanc := anchors_mem hv
      refine ⟨hpos_new, hsum_new, fun _ => by change 1 ≤ S + ∑ x ∈ B, x; omega, fun m n hcard hmem_sum => ?_⟩
      change 2 ≤ (Finset.Icc m n ∩ (P ∪ B)).card at hcard
      change ∑ x ∈ Finset.Icc m n ∩ (P ∪ B), x ∈ P ∪ B at hmem_sum
      let I := Finset.Icc m n ∩ (P ∪ B)
      let IP := I ∩ P
      let IB := I ∩ B
      have hI_eq : I = IP ∪ IB := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hP | hB
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hP⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hB⟩)
        · intro hx
          rcases Finset.mem_union.mp hx with hP | hB
          · exact (Finset.mem_inter.mp hP).1
          · exact (Finset.mem_inter.mp hB).1
      have hdj_I : Disjoint IP IB := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hsum_split : ∑ x ∈ I, x = ∑ x ∈ IP, x + ∑ x ∈ IB, x := by
        rw [hI_eq, Finset.sum_union hdj_I]
      have hsum_IP_le : ∑ x ∈ IP, x ≤ S := by
        rw [hS_eq]; exact Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_inter.mp hx).2
      by_cases hIB_empty : IB = ∅
      · have hI_IP : I = Finset.Icc m n ∩ P := by
          ext x; constructor
          · intro hx
            have hx_u := (Finset.mem_inter.mp hx).2
            rcases Finset.mem_union.mp hx_u with hP | hB
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hP⟩
            · exfalso; have : x ∈ IB := Finset.mem_inter.mpr ⟨hx, hB⟩; simp [hIB_empty] at this
          · intro hx
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩
        have hcard_IP : 2 ≤ (Finset.Icc m n ∩ P).card := by
          have : 2 ≤ I.card := hcard; rwa [hI_IP] at this
        have hmem_IP : ∑ x ∈ Finset.Icc m n ∩ P, x ∈ P ∪ B := by
          have : ∑ x ∈ I, x ∈ P ∪ B := hmem_sum; rwa [hI_IP] at this
        have hleS : ∑ x ∈ Finset.Icc m n ∩ P, x ≤ S := by rw [hS_eq]; exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
        rcases Finset.mem_union.mp hmem_IP with hP | hB
        · exact hP_csf m n hcard_IP hP
        · have := (mem_blockSet_bounds hv hB).1; omega
      · have hIB_ne : IB.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIB_empty
        have hsum_IB_ge : p.y1 ≤ ∑ x ∈ IB, x := by
          obtain ⟨b, hb⟩ := hIB_ne
          have h1' := (mem_blockSet_bounds hv (Finset.mem_inter.mp hb).2).1
          have h2' := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb
          dsimp only [id] at h2'; omega
        have hsum_in_B : ∑ x ∈ I, x ∈ B :=
          (Finset.mem_union.mp hmem_sum).resolve_left (fun hP => by
            have h1 := hP_le_S _ hP
            change ∑ x ∈ I, x ≤ S at h1
            omega)
        have hsum_le_M : ∑ x ∈ I, x ≤ p.M := (mem_blockSet_bounds hv hsum_in_B).2
        by_cases hIP_empty : IP = ∅
        · rw [hIP_empty, Finset.empty_union] at hI_eq
          have hIB_card_le3 : IB.card ≤ 3 := by
            by_contra hgt4
            have hconsec : ∀ x y z, x ∈ IB → z ∈ IB → x < y → y < z → y ∈ blockSet p → y ∈ IB :=
              fun x y z hx hz hxy hyz hyB => by
                have hxI := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1
                have hzI := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1).2
                exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hyB⟩, hyB⟩
            have hsum_IB_in_B : ∑ x ∈ IB, x ∈ B := by
              have : ∑ x ∈ I, x ∈ B := hsum_in_B; rwa [hI_eq] at this
            exact blockSet_internal_len4_not_mem hv (fun x hx => (Finset.mem_inter.mp hx).2) (Nat.lt_of_not_ge hgt4) hconsec hsum_IB_in_B
          have hIB_ge2 : 2 ≤ IB.card := by
            have : 2 ≤ I.card := hcard; rwa [hI_eq] at this
          by_cases hc2 : IB.card = 2
          · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
            have ha_m : a ∈ IB := hpair ▸ Finset.mem_insert_self a {b}
            have hb_m : b ∈ IB := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            have hse : ∑ x ∈ I, x = a + b := by rw [hI_eq, hpair, Finset.sum_pair hab]
            have hord : ∀ u v, u ∈ IB → v ∈ IB → u < v → IB = {u, v} → ∑ x ∈ I, x = u + v → False :=
              fun u v hum hvm huv hpair' hse' => by
                have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hum).1).1
                have hvI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hvm).1).1
                have hgap : ∀ x, u < x → x < v → x ∉ B := fun x h1 h2 hxB => by
                  have hxIB : x ∈ IB := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hxB⟩, hxB⟩
                  rw [hpair'] at hxIB; simp only [Finset.mem_insert, Finset.mem_singleton] at hxIB; omega
                exact blockSet_pair_not_mem hv (Finset.mem_inter.mp hum).2 (Finset.mem_inter.mp hvm).2 huv hgap (hse' ▸ hsum_in_B)
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hord a b ha_m hb_m hlt hpair hse
            · exact hord b a hb_m ha_m hgt (by rw [hpair, Finset.pair_comm]) (by omega)
          · have hc3 : IB.card = 3 := by omega
            let e := IB.orderEmbOfFin hc3
            let u := e ⟨0, by omega⟩; let v := e ⟨1, by omega⟩; let w := e ⟨2, by omega⟩
            have huv : u < v := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
            have hvw : v < w := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
            have hIB_eq : IB = {u, v, w} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact IB.orderEmbOfFin_mem hc3 _
              · rw [hc3, Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (ne_of_lt hvw)]
            have hu_m : u ∈ IB := IB.orderEmbOfFin_mem hc3 _
            have hv_m : v ∈ IB := IB.orderEmbOfFin_mem hc3 _
            have hw_m : w ∈ IB := IB.orderEmbOfFin_mem hc3 _
            have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu_m).1).1
            have hwI := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw_m).1).1
            have hconsec : ∀ x, u < x → x < w → x ∈ B → x = v := fun x h1 h2 hxB => by
              have hxIB : x ∈ IB := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hxB⟩, hxB⟩
              rw [hIB_eq] at hxIB; simp only [Finset.mem_insert, Finset.mem_singleton] at hxIB; omega
            have hse : ∑ x ∈ I, x = u + v + w := by
              rw [hI_eq, hIB_eq, Finset.sum_insert (by simp; omega), Finset.sum_pair (ne_of_lt hvw)]; ring
            exact blockSet_triple_not_mem hv (Finset.mem_inter.mp hu_m).2 (Finset.mem_inter.mp hv_m).2
              (Finset.mem_inter.mp hw_m).2 huv hvw hconsec (hse ▸ hsum_in_B)
        · -- Crossing run: `IP` nonempty and `IB` is strictly a prefix of `[y1, y2, y2+4, ..., y2+24]`!
          have hIP_ne : IP.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIP_empty
          have hsum_IP_pos : 1 ≤ ∑ x ∈ IP, x := by
            obtain ⟨a, ha⟩ := hIP_ne
            have := hP_pos a (Finset.mem_inter.mp ha).2
            have := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
            dsimp only [id] at this; omega
          obtain ⟨a0, ha0⟩ := hIP_ne
          have ha0_lo := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha0).1).1).1
          have ha0_le := hP_le_S a0 (Finset.mem_inter.mp ha0).2
          have hIB_card_le8 : IB.card ≤ 8 := by
            by_contra hgt9
            have hsum_ge9 : 9 * p.y1 ≤ ∑ x ∈ IB, x :=
              calc 9 * p.y1 ≤ IB.card * p.y1 := Nat.mul_le_mul_right _ (by omega)
                _ = ∑ _x ∈ IB, p.y1 := by simp
                _ ≤ ∑ x ∈ IB, x := Finset.sum_le_sum fun x hx => (mem_blockSet_bounds hv (Finset.mem_inter.mp hx).2).1
            have h9 : p.M < 9 * p.y1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            omega
          have h_in_B_prefix : ∀ x ∈ B, x ∈ IB → ∀ y ∈ B, y ≤ x → y ∈ IB := fun x _ hxIB y hyB hle => by
            have hxI := (Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hxIB).1).1).2
            have hy_ge := (mem_blockSet_bounds hv hyB).1
            exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ hyB⟩, hyB⟩
          let ys : ℕ → ℕ
            | 0 => p.y1 | 1 => p.y2 | 2 => p.y2 + 4 | 3 => p.y2 + 8
            | 4 => p.y2 + 12 | 5 => p.y2 + 16 | 6 => p.y2 + 20 | _ => p.y2 + 24
          have hy_mem_fn : ∀ i : ℕ, i < 8 → ys i ∈ B := fun i hi => by
            interval_cases i
            · exact hanc.1
            · exact hanc.2.1
            · exact hanc.2.2.1
            · exact hanc.2.2.2.1
            · exact hanc.2.2.2.2.1
            · exact hanc.2.2.2.2.2.1
            · exact hanc.2.2.2.2.2.2.1
            · exact hanc.2.2.2.2.2.2.2
          have hIB_no_extra : ∀ z ∈ IB, z ∈ ({p.y1, p.y2, p.y2+4, p.y2+8, p.y2+12, p.y2+16, p.y2+20, p.y2+24} : Finset ℕ) := by
            intro z hzIB
            by_contra hnot
            have hzB := (Finset.mem_inter.mp hzIB).2
            have hz_ge : p.y2 + 24 < z := by
              have h1' := mem_blockSet_bounds hv hzB
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push_neg at hnot
              rcases mem_blockSet_iff.mp hzB with h | h
              · have hlo := h.1; have hm := h.2.2.1; have h1m := hv.hy1_eq; have h2m := hv.hy2_m
                have hgap1 := h.2.2.2.1; obtain ⟨t, ht⟩ := hv.hdvd; omega
              · have := h.1; have := hs.2.2.2.1; have := hs.2.1; omega
            have hsub9 : ({p.y1, p.y2, p.y2+4, p.y2+8, p.y2+12, p.y2+16, p.y2+20, p.y2+24, z} : Finset ℕ) ⊆ IB := by
              intro w hw
              have := hv.hy2_lo; have := hv.hS_pos
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact h_in_B_prefix z hzB hzIB _ hanc.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.2.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.2.2.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.2.2.2.2.1 (by omega)
              · exact h_in_B_prefix z hzB hzIB _ hanc.2.2.2.2.2.2.2 (by omega)
              · exact hzIB
            have hc9 : ({p.y1, p.y2, p.y2+4, p.y2+8, p.y2+12, p.y2+16, p.y2+20, p.y2+24, z} : Finset ℕ).card = 9 := by
              have := hv.hy2_lo; have := hv.hS_pos
              rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
                  Finset.card_singleton]
            have := Finset.card_le_card hsub9; omega
          have hcard_pos : 1 ≤ IB.card := Finset.card_pos.mpr hIB_ne
          have hIB_eq_pref : IB = (Finset.range IB.card).image ys := by
            have hlt_y : StrictMonoOn ys (Set.Iio 8) := fun i hi j hj hij => by
              have := hv.hy2_lo; have := hv.hS_pos
              simp only [Set.mem_Iio] at hi hj
              interval_cases i <;> interval_cases j <;> dsimp [ys] <;> omega
            have hdown : ∀ i j : ℕ, i < j → j < 8 → ys j ∈ IB → ys i ∈ IB := fun i j hij hj hmj =>
              h_in_B_prefix _ (hy_mem_fn j hj) hmj _ (hy_mem_fn i (by omega)) (le_of_lt (hlt_y (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hj) hij))
            have hsub_IB : IB ⊆ (Finset.range IB.card).image ys := by
              intro z hzIB
              have hz_in := hIB_no_extra z hzIB
              have hex_j : ∃ j : ℕ, j < 8 ∧ ys j = z := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
                rcases hz_in with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact ⟨0, by omega, rfl⟩
                · exact ⟨1, by omega, rfl⟩
                · exact ⟨2, by omega, rfl⟩
                · exact ⟨3, by omega, rfl⟩
                · exact ⟨4, by omega, rfl⟩
                · exact ⟨5, by omega, rfl⟩
                · exact ⟨6, by omega, rfl⟩
                · exact ⟨7, by omega, rfl⟩
              obtain ⟨j, hj8, rfl⟩ := hex_j
              have hj_sub : (Finset.range (j + 1)).image ys ⊆ IB := fun w hw => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
                have hi_le : i ≤ j := by have := Finset.mem_range.mp hi; omega
                rcases eq_or_lt_of_le hi_le with rfl | hlt
                · exact hzIB
                · exact hdown i j hlt hj8 hzIB
              have hc_le : j + 1 ≤ IB.card := by
                have := Finset.card_le_card hj_sub
                rw [Finset.card_image_of_injOn (fun a ha b hb heq => by
                  have ha8 : a < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp ha); omega
                  have hb8 : b < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp hb); omega
                  exact hlt_y.injOn ha8 hb8 heq), Finset.card_range] at this
                exact this
              exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
            refine Finset.eq_of_subset_of_card_le hsub_IB ?_
            rw [Finset.card_image_of_injOn (fun a ha b hb heq => by
              have ha8 : a < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp ha); omega
              have hb8 : b < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp hb); omega
              exact hlt_y.injOn ha8 hb8 heq), Finset.card_range]
          have hsum_IB : ∑ x ∈ IB, x = ∑ i ∈ Finset.range IB.card, ys i := by
            conv_lhs => rw [hIB_eq_pref]
            rw [Finset.sum_image (fun a ha b hb heq => by
              have := hv.hy2_lo; have := hv.hS_pos
              have ha8 : a < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp ha); omega
              have hb8 : b < 8 := by have := Finset.mem_range.mp (Finset.mem_coe.mp hb); omega
              interval_cases a <;> interval_cases b <;> dsimp [ys] at heq <;> omega)]
          rw [hsum_IB] at hsum_split; rw [hsum_split] at hsum_in_B
          have hsum_mem := mem_blockSet_iff.mp hsum_in_B
          interval_cases hc : IB.card
          · simp only [Finset.range_one, Finset.sum_singleton, ys] at hsum_mem
            rcases hsum_mem with h | h
            · exact h.2.2.2.1 ⟨by omega, by have := hv.hy2_lo; omega⟩
            · have := h.1; have := hv.hy2_lo; omega
          · rw [show ∑ i ∈ Finset.range 2, ys i = p.y1 + p.y2 by norm_num [Finset.sum_range_succ, ys]] at hsum_mem
            rcases hsum_mem with h | h
            · exact h.2.2.2.2 ⟨by have := hv.hl2_hi; omega, by have := hv.hh2_lo; omega⟩
            · have := h.1; have := hv.hh2_lo; omega
          · rw [show ∑ i ∈ Finset.range 3, ys i = p.y1 + 2 * p.y2 + 4 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl3_hi; omega
            · exact h.2.2.2.2.2.1 ⟨by have := hv.hl3_hi; omega, by have := hv.hh3_lo; omega⟩
          · rw [show ∑ i ∈ Finset.range 4, ys i = p.y1 + 3 * p.y2 + 12 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl4_hi; omega
            · exact h.2.2.2.2.2.2.1 ⟨by have := hv.hl4_hi; omega, by have := hv.hh4_lo; omega⟩
          · rw [show ∑ i ∈ Finset.range 5, ys i = p.y1 + 4 * p.y2 + 24 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl5_hi; omega
            · exact h.2.2.2.2.2.2.2.1 ⟨by have := hv.hl5_hi; omega, by have := hv.hh5_lo; omega⟩
          · rw [show ∑ i ∈ Finset.range 6, ys i = p.y1 + 5 * p.y2 + 40 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl6_hi; omega
            · exact h.2.2.2.2.2.2.2.2.1 ⟨by have := hv.hl6_hi; omega, by have := hv.hh6_lo; omega⟩
          · rw [show ∑ i ∈ Finset.range 7, ys i = p.y1 + 6 * p.y2 + 60 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl7_hi; omega
            · exact h.2.2.2.2.2.2.2.2.2.1 ⟨by have := hv.hl7_hi; omega, by have := hv.hh7_lo; omega⟩
          · rw [show ∑ i ∈ Finset.range 8, ys i = p.y1 + 7 * p.y2 + 84 by norm_num [Finset.sum_range_succ, ys]; ring] at hsum_mem
            rcases hsum_mem with h | h
            · have := h.2.1; have := hv.hl8_hi; omega
            · exact h.2.2.2.2.2.2.2.2.2.2 ⟨by have := hv.hl8_hi; omega, by have := hv.hh8_lo; omega⟩

lemma prefixSum_eq (k : ℕ) : prefixSum k = ∑ x ∈ prefixSet k, x := (stageState_props k).2.1
lemma prefixSum_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ prefixSum k := (stageState_props k).2.2.1 hk
lemma prefixSet_succ {k : ℕ} (hk : 1 ≤ k) :
    prefixSet (k + 1) = prefixSet k ∪ blockSet (paramsAt (k + 1)) := by
  cases k with | zero => omega | succ k' => rfl

lemma mem_prefixSet_of_le {k m x : ℕ} (hk : 1 ≤ k) (hx : x ∈ prefixSet k) (hle : k ≤ m) :
    x ∈ prefixSet m := by
  induction m, hle using Nat.le_induction with
  | base => exact hx
  | succ m hm ih => rw [prefixSet_succ (by omega)]; exact Finset.mem_union_left _ ih

lemma params_M_le_prefixSum {k : ℕ} (hk : 2 ≤ k) : (paramsAt k).M ≤ prefixSum k := by
  set p := paramsAt k
  have hv : Valid2Adic p (prefixSum (k - 1)) := mkParams2Adic_valid (prefixSum_pos (by omega))
  have hs := valid_sep hv
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hSp := hv.hS_pos
  have ⟨_, _, _, _, hM3_l3, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b, h7a, h7b, h8a, h8b, hh8_lt, _, _, _, _⟩ := hs
  have hmem1 : p.M - 1 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
    ⟨by omega, by omega, by omega, by omega, by omega,
     fun h => by omega, fun h => by omega, fun h => by omega,
     fun h => by omega, fun h => by omega, fun h => by omega⟩)
  have hmem2 : p.M - 3 ∈ blockSet p := mem_blockSet_iff.mpr (Or.inr
    ⟨by omega, by omega, by omega, by omega, by omega,
     fun h => by omega, fun h => by omega, fun h => by omega,
     fun h => by omega, fun h => by omega, fun h => by omega⟩)
  have hsub : ({p.M - 1, p.M - 3} : Finset ℕ) ⊆ prefixSet k := by
    intro x hx; rw [show k = (k - 1) + 1 by omega, prefixSet_succ (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_union_right _ (by simpa [show (k - 1) + 1 = k by omega] using ‹_›)
  have hsum2 := Finset.sum_le_sum_of_subset (f := fun y => y) hsub
  rw [Finset.sum_pair (by omega), ← prefixSum_eq k] at hsum2
  change p.M - 1 + (p.M - 3) ≤ prefixSum k at hsum2; omega

lemma params_M_strictMono {k : ℕ} (hk : 2 ≤ k) : (paramsAt k).M < (paramsAt (k + 1)).M := by
  have h1 := params_M_le_prefixSum hk
  have hv : Valid2Adic (paramsAt (k + 1)) (prefixSum k) := mkParams2Adic_valid (prefixSum_pos (by omega))
  have h2 := hv.hge_s; omega

def A_set : Set ℕ := {x | ∃ k, x ∈ prefixSet k}

lemma A_set_infinite : A_set.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  let k := max 2 (10 * B + 10)
  have hk : 2 ≤ k := le_max_left _ _
  have hS : 1 ≤ prefixSum (k - 1) := prefixSum_pos (by omega)
  have hv : Valid2Adic (paramsAt k) (prefixSum (k - 1)) := mkParams2Adic_valid hS
  have hkm : k * prefixSum (k - 1) ≤ (paramsAt k).M := mkParams2Adic_M_ge_kS k _
  have hM_ge : k ≤ (paramsAt k).M := le_trans (by simpa using Nat.mul_le_mul_left k hS) hkm
  have hy1_gt : B < (paramsAt k).y1 := by
    have := hv.hy1_eq; obtain ⟨t, ht⟩ := hv.hdvd; have := le_max_right 2 (10 * B + 10); omega
  have hmem : (paramsAt k).y1 ∈ A_set := ⟨k, by
    rw [show k = (k - 1) + 1 by omega, prefixSet_succ (by omega)]
    exact Finset.mem_union_right _ (by simpa [show (k - 1) + 1 = k by omega] using (anchors_mem hv).1)⟩
  have := hB hmem; omega

noncomputable def a2Seq : ℕ → ℕ := Nat.nth (· ∈ A_set)

theorem a2Seq_pos (n : ℕ) : 1 ≤ a2Seq n := by
  obtain ⟨k, hk⟩ := Nat.nth_mem_of_infinite A_set_infinite n
  exact (stageState_props k).1 _ hk

theorem a2Seq_strictMono : StrictMono a2Seq := Nat.nth_strictMono A_set_infinite

lemma a2Seq_range : Set.range a2Seq = A_set := Nat.range_nth_of_infinite A_set_infinite

theorem a2Seq_socf : Erdos839V2.SumOfConsecutiveFree a2Seq := by
  intro i j k hjk hki heq
  by_cases hjk_eq : j = k
  · subst hjk_eq; simp at heq; exact absurd heq (ne_of_gt (a2Seq_strictMono hki))
  have hjk_lt : j < k := lt_of_le_of_ne hjk hjk_eq
  obtain ⟨Kj, hKj⟩ := Nat.nth_mem_of_infinite A_set_infinite j
  obtain ⟨Kk, hKk⟩ := Nat.nth_mem_of_infinite A_set_infinite k
  obtain ⟨Ki, hKi0⟩ := Nat.nth_mem_of_infinite A_set_infinite i
  let K := max (max Kj Kk) (max Ki 1)
  have hKj_le : Kj ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKk_le : Kk ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKi_le : Ki ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKi : a2Seq i ∈ prefixSet K := mem_prefixSet_of_le (by
    cases Ki with | zero => simp [prefixSet, stageState] at hKi0 | succ n => exact Nat.succ_pos n) hKi0 hKi_le
  have hsub_K : ∀ l ∈ Finset.Icc j k, a2Seq l ∈ prefixSet K := by
    intro l hl
    have hl_le : l ≤ i := by have := Finset.mem_Icc.mp hl; omega
    obtain ⟨Kl, hKl0⟩ := Nat.nth_mem_of_infinite A_set_infinite l
    by_cases hmem : a2Seq l ∈ prefixSet K
    · exact hmem
    · exfalso
      have hKl_gt : K < Kl := by
        by_contra hle; push_neg at hle
        have hKl1 : 1 ≤ Kl := by cases Kl with | zero => simp [prefixSet, stageState] at hKl0 | succ n => exact Nat.succ_pos n
        exact hmem (mem_prefixSet_of_le hKl1 hKl0 hle)
      have hlt_a : a2Seq l < a2Seq i := a2Seq_strictMono (by have := Finset.mem_Icc.mp hl; omega)
      have hnew_gt : ∀ r : ℕ, K < r → ∀ z ∈ prefixSet r, z ∉ prefixSet K → prefixSum K < z := by
        intro r hr; induction r, hr using Nat.le_induction with
        | base =>
          intro z hz hnot
          rw [prefixSet_succ hK1] at hz
          have hzB : z ∈ blockSet (paramsAt (K + 1)) := (Finset.mem_union.mp hz).resolve_left hnot
          have hv := mkParams2Adic_valid (k := K + 1) (S := prefixSum K) (prefixSum_pos hK1)
          have := (mem_blockSet_bounds hv hzB).1; have := (valid_sep hv).1; omega
        | succ r hr ih =>
          intro z hz hnot
          rw [prefixSet_succ (by omega)] at hz
          rcases Finset.mem_union.mp hz with hzP | hzB
          · exact ih z hzP hnot
          · have hv := mkParams2Adic_valid (k := r + 1) (S := prefixSum r) (prefixSum_pos (by omega))
            have h1 := (mem_blockSet_bounds hv hzB).1
            have h2 := (valid_sep hv).1
            have h3 : prefixSum K ≤ prefixSum r := by
              rw [prefixSum_eq K, prefixSum_eq r]
              exact Finset.sum_le_sum_of_subset fun w hw => mem_prefixSet_of_le hK1 hw (by omega)
            omega
      have := hnew_gt Kl hKl_gt (a2Seq l) hKl0 hmem
      have hi_le : a2Seq i ≤ prefixSum K := by
        rw [prefixSum_eq]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hKi
      omega
  have hIcc_eq : (Finset.Icc j k).image a2Seq = Finset.Icc (a2Seq j) (a2Seq k) ∩ prefixSet K := by
    ext x; constructor
    · intro hx; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      have hlI := Finset.mem_Icc.mp hl
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨a2Seq_strictMono.monotone hlI.1, a2Seq_strictMono.monotone hlI.2⟩, hsub_K l hl⟩
    · intro hx; obtain ⟨hxI, hxK⟩ := Finset.mem_inter.mp hx
      have hxA : x ∈ Set.range a2Seq := by rw [a2Seq_range]; exact ⟨K, hxK⟩
      obtain ⟨l, rfl⟩ := hxA
      have hxI' := Finset.mem_Icc.mp hxI
      exact Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨a2Seq_strictMono.le_iff_le.mp hxI'.1, a2Seq_strictMono.le_iff_le.mp hxI'.2⟩, rfl⟩
  have hcard : 2 ≤ (Finset.Icc (a2Seq j) (a2Seq k) ∩ prefixSet K).card := by
    rw [← hIcc_eq, Finset.card_image_of_injective _ a2Seq_strictMono.injective, Nat.card_Icc]; omega
  have hsum_eq : ∑ x ∈ Finset.Icc (a2Seq j) (a2Seq k) ∩ prefixSet K, x = ∑ l ∈ Finset.Icc j k, a2Seq l := by
    rw [← hIcc_eq, Finset.sum_image (fun _ _ _ _ h => a2Seq_strictMono.injective h)]
  exact (stageState_props K).2.2.2 (a2Seq j) (a2Seq k) hcard (by
    change ∑ x ∈ Finset.Icc (a2Seq j) (a2Seq k) ∩ prefixSet K, x ∈ prefixSet K
    rw [hsum_eq, ← heq]; exact hKi)

/-- Telescoping lower bound for a mod-`m` arithmetic progression (`m ≥ 1`). -/
private lemma ap_recip_sum_ge (m a b r : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hr : r < m) (hlo : a + m ≤ b) :
    (1 / (m : ℝ)) * (Real.log (b : ℝ) - Real.log ((a + m : ℕ) : ℝ)) ≤
      ∑ x ∈ (Finset.Icc a b).filter (fun x => x % m = r), (1 : ℝ) / (x : ℝ) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (1 / (m : ℝ)) * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnm : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hnm hnR)
    rw [Real.log_div (ne_of_gt hnm) (ne_of_gt hnR)] at hlog
    have hrhs : ((n + m : ℕ) : ℝ) / (n : ℝ) - 1 = (m : ℝ) / (n : ℝ) := by
      push_cast; field_simp [ne_of_gt hnR]; ring
    rw [hrhs] at hlog
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmul : (1 / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by field_simp [ne_of_gt hmR]
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  let first := a + (r + m - a % m) % m
  have hf_ge : a ≤ first := by omega
  have hf_le : first < a + m := by have : (r + m - a % m) % m < m := Nat.mod_lt _ (by omega); omega
  have hf_mod : first % m = r := by
    dsimp [first]; have hm_lt : a % m < m := Nat.mod_lt a (by omega)
    calc (a + (r + m - a % m) % m) % m
        = (a + (r + m - a % m)) % m := Nat.add_mod_mod _ _ _
      _ = (a % m + (r + m - a % m)) % m := (Nat.mod_add_mod _ _ _).symm
      _ = (r + m) % m := by congr 1; omega
      _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  let cnt := (b - first) / m
  have hinj : Function.Injective (fun i : ℕ => first + m * i) := fun i j h => by
    dsimp at h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel h)
  have hsub : (Finset.range (cnt + 1)).image (fun i => first + m * i) ⊆
      (Finset.Icc a b).filter (fun x => x % m = r) := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi_le : i ≤ cnt := by have := Finset.mem_range.mp hi; omega
    have hmc : m * cnt ≤ b - first := Nat.mul_div_le (b - first) m
    have hmi : m * i ≤ m * cnt := Nat.mul_le_mul_left m hi_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show first + m * i = first + i * m by ring, Nat.add_mul_mod_self_right, hf_mod]
  have htele : ∀ n : ℕ,
      (1 / (m : ℝ)) * (Real.log ((first + m * n : ℕ) : ℝ) - Real.log (first : ℝ)) ≤
        ∑ i ∈ Finset.range n, (1 : ℝ) / ((first + m * i : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (first + m * n) (by omega)
      rw [show first + m * n + m = first + m * (n + 1) by ring] at hs; linarith
  have hlast_gt : b ≤ first + m * (cnt + 1) := by
    have hfb : first ≤ b := by omega
    have hda : m * cnt + (b - first) % m = b - first := Nat.div_add_mod (b - first) m
    have hmd : (b - first) % m < m := Nat.mod_lt _ (by omega)
    have h1 : b - first ≤ m * cnt + m := by omega
    have h2 : m * (cnt + 1) = m * cnt + m := by ring
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hf_posR : (0 : ℝ) < (first : ℝ) := by exact_mod_cast (by omega : 0 < first)
  have hlog_hi := Real.log_le_log hb_pos (by exact_mod_cast hlast_gt : (b : ℝ) ≤ ((first + m * (cnt + 1) : ℕ) : ℝ))
  have hlog_lo := Real.log_le_log hf_posR (by exact_mod_cast (le_of_lt hf_le) : (first : ℝ) ≤ ((a + m : ℕ) : ℝ))
  have hsum_img := Finset.sum_image (s := Finset.range (cnt + 1)) (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun i _ j _ h => hinj h)
  have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hsub (fun _ _ _ => by positivity)
  have hm_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  nlinarith [htele (cnt + 1)]

/-- Reciprocal sum constant `c2Adic = (3 / 4) * log 3` (`c2Adic / log 2 ≈ 1.18872`). -/
noncomputable def c2Adic : ℝ := (3 / 4 : ℝ) * Real.log 3

/-- Pure-`Nat` certificate: `(118 / 100) * log 2 < (3 / 4) * log 3` via `2^118 < 3^75`. -/
theorem a2_recip_const_gt_118 : (118 / 100 : ℝ) * Real.log 2 < c2Adic := by
  have hp : (2 : ℕ) ^ 118 < 3 ^ 75 := by norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 118)
    (by exact_mod_cast hp : (2 : ℝ) ^ 118 < (3 : ℝ) ^ 75)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog; unfold c2Adic; linarith

private lemma card_gap_mod2_le (lo hi : ℕ) :
    ((Finset.Icc (lo + 1) (hi - 1)).filter (fun x => x % 2 = 1)).card ≤ hi - lo := by
  have := Finset.card_filter_le (Finset.Icc (lo + 1) (hi - 1)) (fun x => x % 2 = 1)
  simp only [Nat.card_Icc] at this; omega

private lemma block_sum_ge_F_minus_R (p : Params2Adic) :
    (∑ x ∈ (Finset.Icc p.y1 (p.M / 3)).filter (fun x => x % 4 = 2), (1 : ℝ) / (x : ℝ)) +
    (∑ x ∈ (Finset.Icc (p.M / 3 + 1) p.M).filter (fun x => x % 2 = 1), (1 : ℝ) / (x : ℝ)) -
    ((∑ x ∈ ((Finset.Icc (p.y1 + 1) (p.y2 - 1)).filter (fun x => x % 4 = 2)) ∪
            ((Finset.Icc (p.l2 + 1) (p.h2 - 1)).filter (fun x => x % 4 = 2)), (1 : ℝ) / (x : ℝ)) +
     (∑ x ∈ ((Finset.Icc (p.l3 + 1) (p.h3 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l4 + 1) (p.h4 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l5 + 1) (p.h5 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l6 + 1) (p.h6 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l7 + 1) (p.h7 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l8 + 1) (p.h8 - 1)).filter (fun x => x % 2 = 1)) ∪
            ({2 * (p.M / 3) - 1, p.M - 7} : Finset ℕ), (1 : ℝ) / (x : ℝ))) ≤
    ∑ x ∈ blockSet p, (1 : ℝ) / (x : ℝ) := by
  let F1 := (Finset.Icc p.y1 (p.M / 3)).filter (fun x => x % 4 = 2)
  let F0 := (Finset.Icc (p.M / 3 + 1) p.M).filter (fun x => x % 2 = 1)
  let R1 := ((Finset.Icc (p.y1 + 1) (p.y2 - 1)).filter (fun x => x % 4 = 2)) ∪
            ((Finset.Icc (p.l2 + 1) (p.h2 - 1)).filter (fun x => x % 4 = 2))
  let R0 := ((Finset.Icc (p.l3 + 1) (p.h3 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l4 + 1) (p.h4 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l5 + 1) (p.h5 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l6 + 1) (p.h6 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l7 + 1) (p.h7 - 1)).filter (fun x => x % 2 = 1)) ∪
            ((Finset.Icc (p.l8 + 1) (p.h8 - 1)).filter (fun x => x % 2 = 1)) ∪
            ({2 * (p.M / 3) - 1, p.M - 7} : Finset ℕ)
  have hd : Disjoint ((Finset.Icc p.y1 (p.M / 3)).filter (inL1 p))
      ((Finset.Icc (p.M / 3 + 1) p.M).filter (inL0 p)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hsub1 : F1 \ R1 ⊆ (Finset.Icc p.y1 (p.M / 3)).filter (inL1 p) := fun x hx => by
    obtain ⟨hxF, hxR⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxI, hmod⟩ := Finset.mem_filter.mp hxF
    have hI := Finset.mem_Icc.mp hxI
    refine Finset.mem_filter.mpr ⟨hxI, hI.1, hI.2, hmod, ?_, ?_⟩
    · intro ⟨a, b⟩; exact hxR (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod⟩))
    · intro ⟨a, b⟩; exact hxR (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod⟩))
  have hsub0 : F0 \ R0 ⊆ (Finset.Icc (p.M / 3 + 1) p.M).filter (inL0 p) := fun x hx => by
    obtain ⟨hxF, hxR⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxI, hmod⟩ := Finset.mem_filter.mp hxF
    have hI := Finset.mem_Icc.mp hxI
    simp only [R0, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hxR
    refine Finset.mem_filter.mpr ⟨hxI, hI.1, hI.2, hmod,
      by intro h; exact hxR (Or.inr (Or.inl h)),
      by intro h; exact hxR (Or.inr (Or.inr h)),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by omega, by omega⟩, hmod⟩)))))),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hmod⟩)))))),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hmod⟩))))),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hmod⟩)))),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hmod⟩))),
      fun ⟨a, b⟩ => hxR (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hmod⟩))⟩
  have hsdiff_ge : ∀ (F R : Finset ℕ),
      (∑ x ∈ F, (1 : ℝ) / (x : ℝ)) - (∑ x ∈ R, (1 : ℝ) / (x : ℝ)) ≤ ∑ x ∈ F \ R, (1 : ℝ) / (x : ℝ) := fun F R => by
    have h1 := Finset.sum_sdiff (s₁ := F ∩ R) (s₂ := F) Finset.inter_subset_left (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
    have heq : F \ (F ∩ R) = F \ R := by ext x; simp
    rw [heq] at h1
    have h2 : ∑ x ∈ F ∩ R, (1 : ℝ) / (x : ℝ) ≤ ∑ x ∈ R, (1 : ℝ) / (x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
    linarith
  have h1 := le_trans (hsdiff_ge F1 R1) (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity))
  have h0 := le_trans (hsdiff_ge F0 R0) (Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun _ _ _ => by positivity))
  unfold blockSet; rw [Finset.sum_union hd]; linarith

private lemma sum_R1_le {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S) :
    ∑ x ∈ ((Finset.Icc (p.y1 + 1) (p.y2 - 1)).filter (fun x => x % 4 = 2)) ∪
          ((Finset.Icc (p.l2 + 1) (p.h2 - 1)).filter (fun x => x % 4 = 2)), (1 : ℝ) / (x : ℝ) ≤
      (2 * (S + 10) : ℝ) / (p.y1 : ℝ) := by
  have hs := valid_sep hv
  obtain ⟨t, ht⟩ := hv.hdvd; have hge := hv.hge_s; have h1 := hv.hy1_eq
  let g1 := (Finset.Icc (p.y1 + 1) (p.y2 - 1)).filter (fun x => x % 4 = 2)
  let g2 := (Finset.Icc (p.l2 + 1) (p.h2 - 1)).filter (fun x => x % 4 = 2)
  have h2 : g1.card ≤ S + 4 := by
    calc g1.card ≤ (Finset.Icc (p.y1 + 1) (p.y2 - 1)).card := Finset.card_filter_le _ _
      _ = p.y2 - 1 + 1 - (p.y1 + 1) := Nat.card_Icc _ _
      _ ≤ S + 4 := by have := hv.hy2_hi; have := hv.hy2_lo; omega
  have h3 : g2.card ≤ S + 8 := by
    calc g2.card ≤ (Finset.Icc (p.l2 + 1) (p.h2 - 1)).card := Finset.card_filter_le _ _
      _ = p.h2 - 1 + 1 - (p.l2 + 1) := Nat.card_Icc _ _
      _ ≤ S + 8 := by have := hv.hl2_lo; have := hv.hh2_hi; have := hv.hh2_lo; have := hv.hl2_hi; omega
  have hcard : (g1 ∪ g2).card ≤ 2 * (S + 10) := by have := Finset.card_union_le g1 g2; omega
  have hy1_pos : (0 : ℝ) < (p.y1 : ℝ) := by exact_mod_cast (by omega : 0 < p.y1)
  calc ∑ x ∈ g1 ∪ g2, (1 : ℝ) / (x : ℝ)
      ≤ ∑ _x ∈ g1 ∪ g2, (1 : ℝ) / (p.y1 : ℝ) := Finset.sum_le_sum fun x hx => by
        have hge_x : p.y1 ≤ x := by
          have := hs.2.1; have := hv.hy2_lo; have := hv.hS_pos
          simp only [g1, g2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hx
          rcases hx with ⟨⟨a, _⟩, _⟩ | ⟨⟨a, _⟩, _⟩ <;> omega
        exact div_le_div_of_nonneg_left (by norm_num) hy1_pos (by exact_mod_cast hge_x)
    _ = ((g1 ∪ g2).card : ℝ) / (p.y1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hy1_pos)

private lemma sum_R0_le {p : Params2Adic} {S : ℕ} (hv : Valid2Adic p S) :
    ∑ x ∈ ((Finset.Icc (p.l3 + 1) (p.h3 - 1)).filter (fun x => x % 2 = 1)) ∪
          ((Finset.Icc (p.l4 + 1) (p.h4 - 1)).filter (fun x => x % 2 = 1)) ∪
          ((Finset.Icc (p.l5 + 1) (p.h5 - 1)).filter (fun x => x % 2 = 1)) ∪
          ((Finset.Icc (p.l6 + 1) (p.h6 - 1)).filter (fun x => x % 2 = 1)) ∪
          ((Finset.Icc (p.l7 + 1) (p.h7 - 1)).filter (fun x => x % 2 = 1)) ∪
          ((Finset.Icc (p.l8 + 1) (p.h8 - 1)).filter (fun x => x % 2 = 1)) ∪
          ({2 * (p.M / 3) - 1, p.M - 7} : Finset ℕ), (1 : ℝ) / (x : ℝ) ≤
      (6 * (S + 5) + 2 : ℝ) / ((p.M / 3 : ℕ) : ℝ) := by
  have hs := valid_sep hv
  obtain ⟨t, ht⟩ := hv.hdvd; have hge := hv.hge_s
  let g3 := (Finset.Icc (p.l3 + 1) (p.h3 - 1)).filter (fun x => x % 2 = 1)
  let g4 := (Finset.Icc (p.l4 + 1) (p.h4 - 1)).filter (fun x => x % 2 = 1)
  let g5 := (Finset.Icc (p.l5 + 1) (p.h5 - 1)).filter (fun x => x % 2 = 1)
  let g6 := (Finset.Icc (p.l6 + 1) (p.h6 - 1)).filter (fun x => x % 2 = 1)
  let g7 := (Finset.Icc (p.l7 + 1) (p.h7 - 1)).filter (fun x => x % 2 = 1)
  let g8 := (Finset.Icc (p.l8 + 1) (p.h8 - 1)).filter (fun x => x % 2 = 1)
  let sg : Finset ℕ := {2 * (p.M / 3) - 1, p.M - 7}
  have hgap_bd : ∀ lo hi base : ℕ, base - 1 ≤ lo → lo ≤ base → base + S < hi → hi ≤ base + S + 2 →
      hi - lo ≤ S + 3 := fun _ _ _ _ _ _ _ => by omega
  have hg3 : g3.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl3_lo hv.hl3_hi hv.hh3_lo hv.hh3_hi)
  have hg4 : g4.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl4_lo hv.hl4_hi hv.hh4_lo hv.hh4_hi)
  have hg5 : g5.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl5_lo hv.hl5_hi hv.hh5_lo hv.hh5_hi)
  have hg6 : g6.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl6_lo hv.hl6_hi hv.hh6_lo hv.hh6_hi)
  have hg7 : g7.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl7_lo hv.hl7_hi hv.hh7_lo hv.hh7_hi)
  have hg8 : g8.card ≤ S + 3 := le_trans (card_gap_mod2_le _ _) (hgap_bd _ _ _ hv.hl8_lo hv.hl8_hi hv.hh8_lo hv.hh8_hi)
  have hsg : sg.card ≤ 2 := Finset.card_le_two
  have hcard : (g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7 ∪ g8 ∪ sg).card ≤ 6 * (S + 5) + 2 := by
    have u1 := Finset.card_union_le (g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7 ∪ g8) sg
    have u2 := Finset.card_union_le (g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7) g8
    have u3 := Finset.card_union_le (g3 ∪ g4 ∪ g5 ∪ g6) g7
    have u4 := Finset.card_union_le (g3 ∪ g4 ∪ g5) g6
    have u5 := Finset.card_union_le (g3 ∪ g4) g5
    have u6 := Finset.card_union_le g3 g4
    omega
  have hM3_pos : (0 : ℝ) < ((p.M / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p.M / 3)
  have ⟨_, _, _, _, hM3_l3, a, b, c, d, e, f, g, h, i, j, k, _⟩ := hs
  have hl3_l8 : p.l3 < p.h3 ∧ p.h3 < p.l4 ∧ p.l4 < p.h4 ∧ p.h4 < p.l5 ∧ p.l5 < p.h5 ∧
      p.h5 < p.l6 ∧ p.l6 < p.h6 ∧ p.h6 < p.l7 ∧ p.l7 < p.h7 ∧ p.h7 < p.l8 :=
    ⟨a, b, c, d, e, by omega, h, i, j, k⟩
  calc ∑ x ∈ g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7 ∪ g8 ∪ sg, (1 : ℝ) / (x : ℝ)
      ≤ ∑ _x ∈ g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7 ∪ g8 ∪ sg, (1 : ℝ) / ((p.M / 3 : ℕ) : ℝ) := Finset.sum_le_sum fun x hx => by
        have hge_x : p.M / 3 ≤ x := by
          simp only [g3, g4, g5, g6, g7, g8, sg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ((((((⟨⟨x1, _⟩, _⟩ | ⟨⟨x1, _⟩, _⟩) | ⟨⟨x1, _⟩, _⟩) | ⟨⟨x1, _⟩, _⟩) | ⟨⟨x1, _⟩, _⟩) | ⟨⟨x1, _⟩, _⟩) | (rfl | rfl)) <;> omega
        exact div_le_div_of_nonneg_left (by norm_num) hM3_pos (by exact_mod_cast hge_x)
    _ = ((g3 ∪ g4 ∪ g5 ∪ g6 ∪ g7 ∪ g8 ∪ sg).card : ℝ) / ((p.M / 3 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hM3_pos)

lemma block_recip_sum_ge (k : ℕ) (hk : 2 ≤ k) :
    c2Adic - 400 / (k : ℝ) ≤ ∑ x ∈ blockSet (paramsAt k), (1 : ℝ) / (x : ℝ) := by
  set p := paramsAt k
  set S := prefixSum (k - 1)
  have hv : Valid2Adic p S := mkParams2Adic_valid (prefixSum_pos (by omega))
  have hkm : k * S ≤ p.M := mkParams2Adic_M_ge_kS k S
  obtain ⟨t, ht⟩ := hv.hdvd
  have hge := hv.hge_s; have hy1 := hv.hy1_eq
  have hM_pos : 1 ≤ p.M := by omega
  have hF1 := ap_recip_sum_ge 4 p.y1 (p.M / 3) 2 (by norm_num) (by omega) (by norm_num) (by omega)
  have hF0 := ap_recip_sum_ge 2 (p.M / 3 + 1) p.M 1 (by norm_num) (by omega) (by norm_num) (by omega)
  have hB := block_sum_ge_F_minus_R p
  have hR1 := sum_R1_le hv
  have hR0 := sum_R0_le hv
  have hMR : (0 : ℝ) < (p.M : ℝ) := by exact_mod_cast hM_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hv.hS_pos
  have hkSR : (k : ℝ) * (S : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast hkm
  have hkM : (k : ℝ) ≤ (p.M : ℝ) := by linarith [mul_le_mul_of_nonneg_left hSR (le_of_lt hkR)]
  have hM3_eq : ((p.M / 3 : ℕ) : ℝ) = (p.M : ℝ) / 3 := by
    have : 3 * (p.M / 3) = p.M := by omega
    have hR : 3 * ((p.M / 3 : ℕ) : ℝ) = (p.M : ℝ) := by exact_mod_cast this
    linarith
  have hM9_eq : ((p.M / 9 : ℕ) : ℝ) = (p.M : ℝ) / 9 := by
    have : 9 * (p.M / 9) = p.M := by omega
    have hR : 9 * ((p.M / 9 : ℕ) : ℝ) = (p.M : ℝ) := by exact_mod_cast this
    linarith
  have hR1_le : (2 * ((S : ℝ) + 10)) / (p.y1 : ℝ) ≤ 200 / (k : ℝ) := by
    have hy1_lb : (p.M : ℝ) / 9 ≤ (p.y1 : ℝ) := by
      have : p.M ≤ 9 * p.y1 := by omega
      have hR : (p.M : ℝ) ≤ 9 * (p.y1 : ℝ) := by exact_mod_cast this
      linarith
    have hy1_pos : (0 : ℝ) < (p.y1 : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right (by linarith : (S : ℝ) + 10 ≤ 11 * (S : ℝ)) (le_of_lt hkR)
    exact (div_le_div_iff₀ hy1_pos hkR).mpr (by linarith)
  have hR0_le : (6 * ((S : ℝ) + 5) + 2) / ((p.M / 3 : ℕ) : ℝ) ≤ 120 / (k : ℝ) := by
    rw [hM3_eq, div_le_div_iff₀ (by linarith) hkR]
    have hm := mul_le_mul_of_nonneg_right (by linarith : 6 * ((S : ℝ) + 5) + 2 ≤ 38 * (S : ℝ)) (le_of_lt hkR)
    linarith
  have hlog_y1 : Real.log ((p.y1 + 4 : ℕ) : ℝ) - Real.log ((p.M : ℝ) / 9) ≤ 54 / (k : ℝ) := by
    have hpos_y : (0 : ℝ) < ((p.y1 + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p.y1 + 4)
    have hpos_b : (0 : ℝ) < (p.M : ℝ) / 9 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos_y hpos_b)
    rw [Real.log_div (ne_of_gt hpos_y) (ne_of_gt hpos_b)] at hlog
    have hy_R : ((p.y1 + 4 : ℕ) : ℝ) = (p.M : ℝ) / 9 + 6 := by
      have : p.y1 + 4 = p.M / 9 + 6 := by omega
      rw [this]; push_cast; linarith
    have hfrac : ((p.y1 + 4 : ℕ) : ℝ) / ((p.M : ℝ) / 9) - 1 ≤ 54 / (k : ℝ) := by
      rw [div_sub_one (ne_of_gt hpos_b), div_le_div_iff₀ hpos_b hkR]
      linarith [mul_le_mul_of_nonneg_right (by linarith : ((p.y1 + 4 : ℕ) : ℝ) - (p.M : ℝ) / 9 ≤ 6) (le_of_lt hkR)]
    linarith
  have hlog_m3 : Real.log ((p.M / 3 + 3 : ℕ) : ℝ) - Real.log ((p.M : ℝ) / 3) ≤ 9 / (k : ℝ) := by
    have hpos_m : (0 : ℝ) < ((p.M / 3 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p.M / 3 + 3)
    have hpos_b : (0 : ℝ) < (p.M : ℝ) / 3 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos_m hpos_b)
    rw [Real.log_div (ne_of_gt hpos_m) (ne_of_gt hpos_b)] at hlog
    have hm_R : ((p.M / 3 + 3 : ℕ) : ℝ) = (p.M : ℝ) / 3 + 3 := by push_cast; linarith
    have hfrac : ((p.M / 3 + 3 : ℕ) : ℝ) / ((p.M : ℝ) / 3) - 1 ≤ 9 / (k : ℝ) := by
      rw [div_sub_one (ne_of_gt hpos_b), div_le_div_iff₀ hpos_b hkR]
      linarith [mul_le_mul_of_nonneg_right (by linarith : ((p.M / 3 + 3 : ℕ) : ℝ) - (p.M : ℝ) / 3 ≤ 3) (le_of_lt hkR)]
    linarith
  have hlog3_a : Real.log (p.M : ℝ) - Real.log ((p.M : ℝ) / 3) = Real.log 3 := by
    rw [Real.log_div (ne_of_gt hMR) (by norm_num)]; ring
  have hlog3_b : Real.log ((p.M : ℝ) / 3) - Real.log ((p.M : ℝ) / 9) = Real.log 3 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hMR]; norm_num
  rw [hM3_eq] at hF1
  have herr_tot : (1 / 4 : ℝ) * (54 / (k : ℝ)) + (1 / 2 : ℝ) * (9 / (k : ℝ)) +
      200 / (k : ℝ) + 120 / (k : ℝ) ≤ 400 / (k : ℝ) := by
    have : (1 / 4 : ℝ) * (54 / (k : ℝ)) + (1 / 2 : ℝ) * (9 / (k : ℝ)) +
        200 / (k : ℝ) + 120 / (k : ℝ) = (338 : ℝ) / (k : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hkR)
  change (1 / 4 : ℝ) * (Real.log ((p.M : ℝ) / 3) - Real.log ((p.y1 + 4 : ℕ) : ℝ)) ≤ _ at hF1
  change (1 / 2 : ℝ) * (Real.log (p.M : ℝ) - Real.log ((p.M / 3 + 3 : ℕ) : ℝ)) ≤ _ at hF0
  unfold c2Adic; linarith

private lemma prefixSum_le_2_M_sq {k : ℕ} (hk : 2 ≤ k) :
    prefixSum k ≤ 2 * (paramsAt k).M ^ 2 := by
  have hv : Valid2Adic (paramsAt k) (prefixSum (k - 1)) :=
    mkParams2Adic_valid (prefixSum_pos (by omega))
  have hB_sub : blockSet (paramsAt k) ⊆ Finset.Icc 1 (paramsAt k).M := fun x hx => by
    have hbd := mem_blockSet_bounds hv hx; have := hv.hS_pos; have := (valid_sep hv).1
    exact Finset.mem_Icc.mpr ⟨by omega, hbd.2⟩
  have hB_sum : ∑ x ∈ blockSet (paramsAt k), x ≤ (paramsAt k).M ^ 2 := by
    calc ∑ x ∈ blockSet (paramsAt k), x
        ≤ ∑ _x ∈ blockSet (paramsAt k), (paramsAt k).M :=
          Finset.sum_le_sum fun x hx => (mem_blockSet_bounds hv hx).2
      _ = (blockSet (paramsAt k)).card * (paramsAt k).M := by simp
      _ ≤ (paramsAt k).M * (paramsAt k).M :=
          Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hB_sub) (by simp [Nat.card_Icc]))
      _ = (paramsAt k).M ^ 2 := by ring
  have hstep : prefixSum k = prefixSum (k - 1) + ∑ x ∈ blockSet (paramsAt k), x := by
    cases k with | zero => omega | succ k' => cases k' with | zero => omega | succ k'' => rfl
  have hS_le_M : prefixSum (k - 1) ≤ (paramsAt k).M := by have := hv.hge_s; omega
  have hM_ge1 : 1 ≤ (paramsAt k).M := by have := hv.hge_s; omega
  rw [hstep]; nlinarith

private lemma log_M_double_exp_ub : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    Real.log ((paramsAt k).M : ℝ) ≤ C * (2 : ℝ) ^ k := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      Real.log ((paramsAt (k + 1)).M : ℝ) / (2 : ℝ) ^ (k + 1) ≤
        Real.log ((paramsAt k).M : ℝ) / (2 : ℝ) ^ k + (12 + (k : ℝ)) / (2 : ℝ) ^ (k + 1) := by
    intro k hk
    have hS := prefixSum_le_2_M_sq hk
    have hS_pos := prefixSum_pos (k := k) (by omega)
    have hM_pos : 1 ≤ (paramsAt k).M := by
      have hv : Valid2Adic (paramsAt k) (prefixSum (k - 1)) := mkParams2Adic_valid (prefixSum_pos (by omega))
      have := hv.hge_s; omega
    have hM_next_ub : (paramsAt (k + 1)).M ≤ 24000 * (k + 1) * (paramsAt k).M ^ 2 := by
      have hceil := ceil36_le (max ((k + 1) * prefixSum k) (3600 * (prefixSum k + 10)))
      have hm1 : (k + 1) * prefixSum k ≤ 2 * (k + 1) * (paramsAt k).M ^ 2 := by nlinarith
      have hm2 : 3600 * (prefixSum k + 10) ≤ 3600 * (2 * (paramsAt k).M ^ 2 + 10) := by nlinarith
      have hM_sq : 1 ≤ (paramsAt k).M ^ 2 := by nlinarith
      change ceil36 (max ((k + 1) * prefixSum k) (3600 * (prefixSum k + 10))) ≤ _
      have hmax : max ((k + 1) * prefixSum k) (3600 * (prefixSum k + 10)) ≤
          20000 * (k + 1) * (paramsAt k).M ^ 2 := by apply max_le <;> nlinarith
      nlinarith
    have hlog_ub : Real.log ((paramsAt (k + 1)).M : ℝ) ≤ 2 * Real.log ((paramsAt k).M : ℝ) + (12 + (k : ℝ)) := by
      have h1 : Real.log ((paramsAt (k + 1)).M : ℝ) ≤ Real.log ((24000 * (k + 1) * (paramsAt k).M ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log (by
          have hv : Valid2Adic (paramsAt (k + 1)) (prefixSum k) := mkParams2Adic_valid hS_pos
          exact_mod_cast (by have := hv.hge_s; omega : 0 < (paramsAt (k + 1)).M))
          (by exact_mod_cast hM_next_ub)
      have h2 : Real.log ((24000 * (k + 1) * (paramsAt k).M ^ 2 : ℕ) : ℝ) =
          Real.log 24000 + Real.log ((k + 1 : ℕ) : ℝ) + 2 * Real.log ((paramsAt k).M : ℝ) := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hlog24000 : Real.log 24000 ≤ 11 := by
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 24000) (by norm_num : (24000 : ℝ) ≤ (2 : ℝ) ^ 15)
        rw [Real.log_pow] at hl; push_cast at hl; linarith [Real.log_two_lt_d9]
      have hlogk : Real.log ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
        push_cast at this ⊢; linarith
      linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ h2k_pos]
    have heq : (Real.log ((paramsAt k).M : ℝ) / (2 : ℝ) ^ k + (12 + (k : ℝ)) / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1) =
        2 * Real.log ((paramsAt k).M : ℝ) + (12 + (k : ℝ)) := by
      have : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [this]; field_simp
    linarith
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (12 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) ≤ 13 := by
    have haux : ∀ n : ℕ, ∑ j ∈ Finset.range n, (12 + (j : ℝ)) / (2 : ℝ) ^ (j + 1) ≤
        13 - (13 + (n : ℝ)) / (2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep_g : (13 + ((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) +
            (12 + (n : ℝ)) / (2 : ℝ) ^ (n + 1) = (13 + (n : ℝ)) / (2 : ℝ) ^ n := by
          push_cast; have : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          rw [this]; field_simp; ring
        linarith
    intro n; linarith [haux n, show 0 ≤ (13 + (n : ℝ)) / (2 : ℝ) ^ n by positivity]
  let C : ℝ := Real.log ((paramsAt 2).M : ℝ) / 4 + 13
  have hC_pos : 0 < C := by
    have hM2 : 1 < (paramsAt 2).M := by
      have hv : Valid2Adic (paramsAt 2) (prefixSum 1) := mkParams2Adic_valid (prefixSum_pos le_rfl)
      have := hv.hge_s; omega
    dsimp [C]; linarith [Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < (paramsAt 2).M)]
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  have htele : ∀ n : ℕ,
      Real.log ((paramsAt (2 + n)).M : ℝ) / (2 : ℝ) ^ (2 + n) ≤
        Real.log ((paramsAt 2).M : ℝ) / 4 + ∑ j ∈ Finset.range n, (12 + (2 + (j : ℝ))) / (2 : ℝ) ^ (2 + j + 1) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (2 + n) (by omega)
      rw [show 2 + (n + 1) = 2 + n + 1 by omega]; push_cast at hs ⊢; linarith
  have htail : ∑ j ∈ Finset.range (k - 2), (12 + (2 + (j : ℝ))) / (2 : ℝ) ^ (2 + j + 1) ≤ 13 := by
    let f : ℕ → ℝ := fun m => (12 + (m : ℝ)) / (2 : ℝ) ^ (m + 1)
    calc ∑ j ∈ Finset.range (k - 2), (12 + (2 + (j : ℝ))) / (2 : ℝ) ^ (2 + j + 1)
        = ∑ j ∈ Finset.range (k - 2), f (2 + j) := by apply Finset.sum_congr rfl; intro j _; dsimp [f]; push_cast; rfl
      _ = ∑ m ∈ (Finset.range (k - 2)).image (fun j => 2 + j), f m :=
          (Finset.sum_image (f := f) (fun _ _ _ _ h => by omega)).symm
      _ ≤ ∑ m ∈ Finset.range k, f m := by
          have himg : (Finset.range (k - 2)).image (fun j => 2 + j) ⊆ Finset.range k := fun m hm => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by dsimp [f]; positivity)
      _ ≤ 13 := hgeom k
  have ht := htele (k - 2); rw [show 2 + (k - 2) = k by omega] at ht
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; dsimp [C]; linarith

/-- **Headline `2`-adic Twin Reciprocal-Sum Lower Bound (`(3/4) * log 3 / log 2 ≈ 1.18872 ln ln x`).** -/
theorem a2Seq_recip_ge_log_log (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
      (c2Adic / Real.log 2 - ε) * Real.log (Real.log (x : ℝ)) ≤
        ∑ n ∈ (Finset.range x).filter (fun n => a2Seq n ≤ x), (1 : ℝ) / (a2Seq n : ℝ) := by
  obtain ⟨C, hC_pos, hM_ub⟩ := log_M_double_exp_ub
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcb_pos : 0 < c2Adic := by linarith [a2_recip_const_gt_118]
  by_cases hbig : c2Adic / Real.log 2 ≤ ε
  · refine ⟨3, fun x hx => ?_⟩
    have hll_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hl3 : 1 < Real.log (3 : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
      exact le_of_lt (Real.log_pos (lt_of_lt_of_le hl3 (Real.log_le_log (by norm_num) (by exact_mod_cast hx))))
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hll_nn) (Finset.sum_nonneg fun _ _ => by positivity)
  push_neg at hbig
  obtain ⟨K0_raw, hK0_raw⟩ := exists_nat_gt (800 / (ε * Real.log 2))
  let K0 := max 2 K0_raw
  have hK0_2 : 2 ≤ K0 := le_max_left _ _
  have hblock_lb : ∀ k : ℕ, K0 ≤ k →
      c2Adic - (ε / 2) * Real.log 2 ≤ ∑ x ∈ blockSet (paramsAt k), (1 : ℝ) / (x : ℝ) := by
    intro k hk
    have hb := block_recip_sum_ge k (by omega)
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlt : 800 / (ε * Real.log 2) < (k : ℝ) :=
      lt_of_lt_of_le hK0_raw (by exact_mod_cast le_trans (le_max_right 2 K0_raw) hk)
    have herr : 400 / (k : ℝ) ≤ (ε / 2) * Real.log 2 := by
      rw [div_le_iff₀ hkR]; rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    linarith
  have hpref_lb : ∀ m : ℕ,
      (m : ℝ) * (c2Adic - (ε / 2) * Real.log 2) ≤ ∑ x ∈ prefixSet (K0 + m), (1 : ℝ) / (x : ℝ) := by
    intro m; induction m with
    | zero => simp; exact Finset.sum_nonneg fun _ _ => by positivity
    | succ m ih =>
      have hv : Valid2Adic (paramsAt (K0 + m + 1)) (prefixSum (K0 + m)) := mkParams2Adic_valid (prefixSum_pos (by omega))
      have hdisj : Disjoint (prefixSet (K0 + m)) (blockSet (paramsAt (K0 + m + 1))) :=
        Finset.disjoint_left.mpr fun x hxP hxB => by
          have h1 : x ≤ prefixSum (K0 + m) := by
            rw [prefixSum_eq]; exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hxP
          have h2 := (mem_blockSet_bounds hv hxB).1
          have h3 := (valid_sep hv).1; omega
      rw [show K0 + (m + 1) = (K0 + m) + 1 by omega, prefixSet_succ (by omega), Finset.sum_union hdisj]
      push_cast; linarith [hblock_lb (K0 + m + 1) (by omega)]
  let A_shift : ℝ := (K0 + 1 : ℝ) + |Real.log C| / Real.log 2
  let L_req : ℝ := max 1 ((2 * (c2Adic / Real.log 2) * A_shift) / ε)
  obtain ⟨X0_raw, hX0_raw⟩ := exists_nat_gt (Real.exp (Real.exp L_req))
  refine ⟨max ((paramsAt K0).M) X0_raw, fun x hx => ?_⟩
  have hx_M0 : (paramsAt K0).M ≤ x := le_trans (le_max_left _ _) hx
  have hx_X0 : X0_raw ≤ x := le_trans (le_max_right _ _) hx
  have hx_ll : L_req ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 : Real.exp (Real.exp L_req) < (x : ℝ) := lt_of_lt_of_le hX0_raw (by exact_mod_cast hx_X0)
    have h2 : Real.exp L_req < Real.log (x : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
    have h3 : L_req < Real.log (Real.log (x : ℝ)) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h2
    linarith
  have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hx_ll)
  have hex : ∃ r : ℕ, x < (paramsAt r).M := by
    let r := max 2 (x + 1); refine ⟨r, ?_⟩
    have hS := prefixSum_pos (k := r - 1) (by omega)
    have hkm := mkParams2Adic_M_ge_kS r (prefixSum (r - 1))
    have : r ≤ (paramsAt r).M := le_trans (by simpa using Nat.mul_le_mul_left r hS) hkm
    have := le_max_right 2 (x + 1); omega
  let k := Nat.find hex - 1
  have hfind_gt : K0 < Nat.find hex := by
    by_contra hle; push_neg at hle
    have hspec := Nat.find_spec hex
    by_cases h2f : 2 ≤ Nat.find hex
    · have hmono_M : ∀ a b : ℕ, 2 ≤ a → a ≤ b → (paramsAt a).M ≤ (paramsAt b).M := fun a b ha hab => by
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ t ht ih => exact le_trans ih (le_of_lt (params_M_strictMono (by omega)))
      have := hmono_M (Nat.find hex) K0 h2f hle; omega
    · have hM01 : (paramsAt (Nat.find hex)).M = 36000 := by
        have h01 : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0, paramsAt, mkParams2Adic, prefixSum, stageState, ceil36]
        · simp [h1, paramsAt, mkParams2Adic, prefixSum, stageState, ceil36]
      have hM2_ge : 36000 ≤ (paramsAt 2).M := by
        have hv : Valid2Adic (paramsAt 2) (prefixSum 1) := mkParams2Adic_valid (prefixSum_pos le_rfl)
        have := hv.hge_s; omega
      have hmono_M : ∀ r : ℕ, 2 ≤ r → (paramsAt 2).M ≤ (paramsAt r).M := fun r hr => by
        induction r, hr using Nat.le_induction with
        | base => exact le_rfl
        | succ t ht ih => exact le_trans ih (le_of_lt (params_M_strictMono (by omega)))
      have := hmono_M K0 hK0_2; omega
  have hk_ge : K0 ≤ k := by omega
  have hMk_le : (paramsAt k).M ≤ x := not_lt.mp (Nat.find_min hex (by omega))
  have hx_lt_Mnext : x < (paramsAt (k + 1)).M := by
    have : k + 1 = Nat.find hex := by omega
    rw [this]; exact Nat.find_spec hex
  have hsub : prefixSet k ⊆ ((Finset.range x).filter (fun n => a2Seq n ≤ x)).image a2Seq := by
    intro y hy
    have hyA : y ∈ Set.range a2Seq := by rw [a2Seq_range]; exact ⟨k, hy⟩
    obtain ⟨n, rfl⟩ := hyA
    have hy_le : a2Seq n ≤ x := by
      have hbd : ∀ r : ℕ, 2 ≤ r → ∀ z ∈ prefixSet r, z ≤ (paramsAt r).M := by
        intro r hr; induction r, hr using Nat.le_induction with
        | base =>
          intro z hz
          have h1 : prefixSet 2 = {1} ∪ blockSet (paramsAt 2) := rfl
          rw [h1] at hz; rcases Finset.mem_union.mp hz with hz1 | hzB
          · simp at hz1; subst hz1
            have hv2 : Valid2Adic (paramsAt 2) (prefixSum 1) := mkParams2Adic_valid (prefixSum_pos le_rfl)
            have := hv2.hge_s; omega
          · exact (mem_blockSet_bounds (mkParams2Adic_valid (prefixSum_pos le_rfl)) hzB).2
        | succ t ht ih =>
          intro z hz
          rw [prefixSet_succ (by omega)] at hz
          rcases Finset.mem_union.mp hz with hzP | hzB
          · exact le_trans (ih z hzP) (le_of_lt (params_M_strictMono (by omega)))
          · exact (mem_blockSet_bounds (mkParams2Adic_valid (prefixSum_pos (by omega))) hzB).2
      exact le_trans (hbd k (by omega) _ hy) hMk_le
    have hn_lt : n < x := by
      have : n + 1 ≤ a2Seq n := by
        clear hy hy_le; induction n with
        | zero => exact a2Seq_pos 0
        | succ n ih => have := a2Seq_strictMono (Nat.lt_succ_self n); rw [Nat.succ_eq_add_one] at this; omega
      omega
    exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hy_le⟩, rfl⟩
  have hsum_ge : ∑ y ∈ prefixSet k, (1 : ℝ) / (y : ℝ) ≤
      ∑ n ∈ (Finset.range x).filter (fun n => a2Seq n ≤ x), (1 : ℝ) / (a2Seq n : ℝ) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : ℕ => (1 : ℝ) / (y : ℝ)) hsub (fun _ _ _ => by positivity)
    rwa [Finset.sum_image (fun i _ j _ h => a2Seq_strictMono.injective h)] at this
  have hpref_k := hpref_lb (k - K0); rw [show K0 + (k - K0) = k by omega] at hpref_k
  have hlog_x_ub : Real.log (x : ℝ) ≤ C * (2 : ℝ) ^ (k + 1) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have hM2 : 1 ≤ (paramsAt K0).M := by
        have hv : Valid2Adic (paramsAt K0) (prefixSum (K0 - 1)) := mkParams2Adic_valid (prefixSum_pos (by omega))
        have := hv.hge_s; omega
      exact_mod_cast (by omega : 0 < x)
    exact le_trans (Real.log_le_log hx_pos (by exact_mod_cast le_of_lt hx_lt_Mnext)) (hM_ub (k + 1) (by omega))
  have hll_ub : Real.log (Real.log (x : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 + Real.log C := by
    have hlogx_pos : 0 < Real.log (x : ℝ) := by
      have h0 : Real.exp (Real.exp L_req) < (x : ℝ) := lt_of_lt_of_le hX0_raw (by exact_mod_cast hx_X0)
      exact lt_trans (Real.exp_pos _) (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h0)
    have h := Real.log_le_log hlogx_pos hlog_x_ub
    rw [Real.log_mul (ne_of_gt hC_pos) (by positivity), Real.log_pow] at h
    push_cast at h ⊢; linarith
  have hk_lb : Real.log (Real.log (x : ℝ)) / Real.log 2 - A_shift ≤ ((k - K0 : ℕ) : ℝ) := by
    have h2 := (div_le_iff₀ hlog2).mpr (by linarith [le_abs_self (Real.log C)] :
      Real.log (Real.log (x : ℝ)) - |Real.log C| ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2)
    rw [sub_div] at h2
    have hcast : ((k - K0 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - (K0 + 1 : ℝ) := by
      rw [Nat.cast_sub hk_ge]; push_cast; ring
    rw [hcast]; dsimp [A_shift]; linarith
  have hcb_eps_nn : 0 ≤ c2Adic - (ε / 2) * Real.log 2 := by
    have := (le_div_iff₀ hlog2).mp (le_of_lt hbig); linarith
  have hA_absorb : (c2Adic / Real.log 2) * A_shift ≤ (ε / 2) * Real.log (Real.log (x : ℝ)) := by
    have h := le_trans (le_max_right _ _) hx_ll
    rw [div_le_iff₀ hε] at h; linarith
  have hstep1 := mul_le_mul_of_nonneg_right hk_lb hcb_eps_nn
  have hstep2 : (c2Adic / Real.log 2 - ε) * Real.log (Real.log (x : ℝ)) ≤
      (Real.log (Real.log (x : ℝ)) / Real.log 2 - A_shift) * (c2Adic - (ε / 2) * Real.log 2) := by
    have hA_nn : 0 ≤ A_shift := by dsimp [A_shift]; positivity
    have heq : (Real.log (Real.log (x : ℝ)) / Real.log 2 - A_shift) * (c2Adic - (ε / 2) * Real.log 2) =
        (c2Adic / Real.log 2 - ε / 2) * Real.log (Real.log (x : ℝ)) -
        A_shift * (c2Adic - (ε / 2) * Real.log 2) := by field_simp [ne_of_gt hlog2]
    rw [heq]
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcb_le : c2Adic - (ε / 2) * Real.log 2 ≤ c2Adic / Real.log 2 := by
      have : c2Adic ≤ c2Adic / Real.log 2 := (le_div_iff₀ hlog2).mpr (by nlinarith)
      nlinarith
    have hA_bd : A_shift * (c2Adic - (ε / 2) * Real.log 2) ≤ (ε / 2) * Real.log (Real.log (x : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hcb_le hA_nn]
    linarith
  linarith

/-- **Explicit Numerical Corollary:**
    Eventually `1.18 * log (log x) ≤ ∑_{n < x, a2Seq n ≤ x} 1 / a2Seq n`. -/
theorem a2Seq_recip_ge_118_log_log :
    ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
      (118 / 100 : ℝ) * Real.log (Real.log (x : ℝ)) ≤
        ∑ n ∈ (Finset.range x).filter (fun n => a2Seq n ≤ x), (1 : ℝ) / (a2Seq n : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgt : (118 / 100 : ℝ) < c2Adic / Real.log 2 := (lt_div_iff₀ hlog2).mpr a2_recip_const_gt_118
  obtain ⟨X0, hX0⟩ := a2Seq_recip_ge_log_log (c2Adic / Real.log 2 - 118 / 100) (by linarith)
  refine ⟨X0, fun x hx => ?_⟩
  have h := hX0 x hx
  rwa [show c2Adic / Real.log 2 - (c2Adic / Real.log 2 - 118 / 100) = 118 / 100 by ring] at h

end Erdos839DivRecip2Adic
