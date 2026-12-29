import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCert
import Erdos.Proofs.IntervalCSF

/-!
# General Infinite Gluing Theorem for Erdős #839 from Any `IntervalCert` Table

Glues `IntervalCSF`'s `unionRows` over a rapidly growing scale sequence `N_t` and runs
a single greedy pass to produce a strictly increasing `SumOfConsecutiveFree` sequence
`a : ℕ → ℕ` with `upperDensity (Set.range a) ≥ rowsDensity rows`!
-/

namespace Erdos839Interval

open Finset Erdos867Interval

/-! ## 1. Prefix-Agreement of `greedySet` -/

lemma greedyAux_filter_le (xs : List ℕ) (hpw : xs.Pairwise (· < ·)) :
    ∀ kept x, (∀ y ∈ kept, y ≤ x) →
      greedyAux (xs.filter (fun z => decide (z ≤ x))) kept =
      (greedyAux xs kept).filter (fun z => decide (z ≤ x)) := by
  induction xs with
  | nil =>
    intro kept x hk
    simp only [List.filter_nil, greedyAux]
    symm; exact List.filter_eq_self.mpr (fun y hy => decide_eq_true (hk y hy))
  | cons a rest ih =>
    intro kept x hk
    have hrest_pw := (List.pairwise_cons.mp hpw).2
    have hrest_gt := (List.pairwise_cons.mp hpw).1
    by_cases hax : a ≤ x
    · simp only [List.filter_cons, decide_eq_true hax, ↓reduceIte, greedyAux]
      by_cases hbad : hasConsecSumDesc kept a = true
      · simp only [hbad, ↓reduceIte]; exact ih hrest_pw kept x hk
      · have hbadF : hasConsecSumDesc kept a = false := by
          cases hh : hasConsecSumDesc kept a <;> simp_all
        simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest_pw (a :: kept) x (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hyk
          · exact hax
          · exact hk y hyk)
    · have hfilt_nil : rest.filter (fun z => decide (z ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz => by have := hrest_gt z hz; simp; omega)
      simp only [List.filter_cons, decide_eq_false hax, Bool.false_eq_true, ↓reduceIte, hfilt_nil, greedyAux]
      have hadd_gt : ∀ (ys : List ℕ) (k : List ℕ), (∀ z ∈ ys, x < z) →
          (greedyAux ys k).filter (fun z => decide (z ≤ x)) = k.filter (fun z => decide (z ≤ x)) := by
        intro ys
        induction ys with
        | nil => intro k _; rfl
        | cons b bs ihb =>
          intro k hgt
          have hb : x < b := hgt b (by simp)
          have hbs : ∀ z ∈ bs, x < z := fun z hz => hgt z (List.mem_cons_of_mem b hz)
          unfold greedyAux
          by_cases hbad : hasConsecSumDesc k b = true
          · simp only [hbad, ↓reduceIte]; exact ihb k hbs
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte, ihb (b :: k) hbs,
              List.filter_cons, decide_eq_false (by omega : ¬ b ≤ x)]
      have hres := hadd_gt (a :: rest) kept (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzr
        · omega
        · have := hrest_gt z hzr; omega)
      change kept = (greedyAux (a :: rest) kept).filter (fun z => decide (z ≤ x))
      rw [hres, List.filter_eq_self.mpr (fun y hy => decide_eq_true (hk y hy))]

lemma greedySet_agree {X X' : Finset ℕ} {x : ℕ}
    (h : ∀ y, y ≤ x → (y ∈ X ↔ y ∈ X')) :
    x ∈ greedySet X ↔ x ∈ greedySet X' := by
  have hfilt : (X.sort (· ≤ ·)).filter (fun z => decide (z ≤ x)) =
               (X'.sort (· ≤ ·)).filter (fun z => decide (z ≤ x)) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    · exact (Finset.pairwise_sort X (· ≤ ·)).filter _
    · exact (Finset.pairwise_sort X' (· ≤ ·)).filter _
    · have hnd1 := (Finset.sort_nodup X (· ≤ ·)).filter (fun z => decide (z ≤ x))
      have hnd2 := (Finset.sort_nodup X' (· ≤ ·)).filter (fun z => decide (z ≤ x))
      apply (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr
      intro y
      simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
      exact ⟨fun ⟨hy, hle⟩ => ⟨(h y hle).mp hy, hle⟩, fun ⟨hy, hle⟩ => ⟨(h y hle).mpr hy, hle⟩⟩
  have h1 := greedyAux_filter_le (X.sort (· ≤ ·)) (sort_pairwise_lt X) [] x (by simp)
  have h2 := greedyAux_filter_le (X'.sort (· ≤ ·)) (sort_pairwise_lt X') [] x (by simp)
  have heq : (greedyAux (X.sort (· ≤ ·)) []).filter (fun z => decide (z ≤ x)) =
             (greedyAux (X'.sort (· ≤ ·)) []).filter (fun z => decide (z ≤ x)) := by
    rw [← h1, ← h2, hfilt]
  unfold greedySet
  simp only [List.mem_toFinset]
  have := congrArg (fun l => x ∈ l) heq
  simpa [List.mem_filter] using this

/-! ## 2. Single-Scale Gluing Deletion Bound -/

/-- Closed-form recursion bound for one scale with `|L| ≤ u`. -/
def levBd (B M : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => B + M * levBd B M i

def scaleErrBd (jMax t1Len u : ℕ) : ℕ :=
  levBd ((u + jMax + 1) * (jMax + 1) + t1Len) (jMax * jMax) (jMax + 1)

theorem single_scale_del_le {rows : List Row} {split jMax N u : ℕ} {L : Finset ℕ}
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hL_pos : ∀ l ∈ L, 0 < l)
    (hL_card : L.card ≤ u)
    (hL_sum : (∑ l ∈ L, l) * (rows.getD 0 defaultRow).ud < (rows.getD 0 defaultRow).un * N)
    (hN_big : (jMax + 2) * (rows.getD 0 defaultRow).ud ≤ N) :
    (unionRows rows N \ greedySet (L ∪ unionRows rows N)).card ≤
      scaleErrBd jMax (type1List rows split jMax).length u := by
  classical
  obtain ⟨hsp_pos, hslt, hjm_pos, hall, h0bd, _, _, hlo, hhi⟩ := checkRowsValid_unpack hv
  set r0 := rows.getD 0 defaultRow
  set T := unionRows rows N
  set Y := L ∪ T
  set A := greedySet Y
  set step := r0.un * N / r0.ud
  have hYpos : ∀ x ∈ Y, 0 < x := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · exact hL_pos x h
    · exact (Finset.mem_Icc.mp (unionRows_subset_Icc hv N h)).1
  obtain ⟨hA_sub, _, hdel_wit⟩ := greedySet_props hYpos
  have hT_gt_step : ∀ x ∈ T, step < x := by
    intro x hx
    obtain ⟨i, ⟨hi, hxi⟩, _⟩ := unique_row_of_mem hv hx
    have h1 := (row_strict_bounds (hall i hi).1 (hall i hi).2.1 hxi).1
    have hu := chain_u_le hv (Nat.zero_le i) hi
    have h0ud := (hall 0 (by omega)).1
    have hmul : r0.un * N < x * r0.ud := by
      have : r0.un * N * (rows.getD i defaultRow).ud < x * r0.ud * (rows.getD i defaultRow).ud := by
        calc _ = (r0.un * (rows.getD i defaultRow).ud) * N := by ring
          _ ≤ ((rows.getD i defaultRow).un * r0.ud) * N := Nat.mul_le_mul_right _ hu
          _ = ((rows.getD i defaultRow).un * N) * r0.ud := by ring
          _ < (x * (rows.getD i defaultRow).ud) * r0.ud := Nat.mul_lt_mul_of_pos_right h1 h0ud
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    have hq := Nat.div_mul_le_self (r0.un * N) r0.ud
    have : step * r0.ud < x * r0.ud := lt_of_le_of_lt hq hmul
    exact Nat.lt_of_mul_lt_mul_right this
  have hL_sum_le_step : ∑ l ∈ L, l ≤ step := by
    have h0ud := (hall 0 (by omega)).1
    have hq : r0.ud * step + r0.un * N % r0.ud = r0.un * N := Nat.div_add_mod (r0.un * N) r0.ud
    have hm : r0.un * N % r0.ud < r0.ud := Nat.mod_lt (r0.un * N) h0ud
    have hsum_lt : (∑ l ∈ L, l) * r0.ud < (step + 1) * r0.ud := by
      calc (∑ l ∈ L, l) * r0.ud < r0.un * N := hL_sum
        _ < (step + 1) * r0.ud := by
            have : (step + 1) * r0.ud = r0.ud * step + r0.ud := by ring
            omega
    have := Nat.lt_of_mul_lt_mul_right hsum_lt
    omega
  have hL_lt_T : ∀ l ∈ L, ∀ x ∈ T, l < x := fun l hl x hx =>
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hl)
      hL_sum_le_step) (hT_gt_step x hx)
  have hgt_cut_of_row_gt : ∀ {a b w : ℕ}, a < b → b < rows.length →
      w ∈ (rows.getD b defaultRow).toFinset N →
      (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w := by
    intro a b w hab hb hw
    have h1 := (row_strict_bounds (hall b hb).1 (hall b hb).2.1 hw).1
    have h2 := chain_le hv a b hab hb
    have hcut := Nat.div_mul_le_self ((rows.getD a defaultRow).vn * N) (rows.getD a defaultRow).vd
    have hvda := (hall a (by omega)).2.1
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
  let Rej (t : ℕ) : Finset ℕ := (T \ A).filter (fun z => z < t)
  set B := (u + jMax + 1) * (jMax + 1) + (type1List rows split jMax).length
  have hstep_rec : ∀ t : ℕ, (Rej t).card ≤ B + (jMax * jMax) * (Rej (t - step)).card := by
    intro t
    set S := Rej t
    let isLow (z : ℕ) : Prop :=
      ∃ m n, 2 ≤ (Finset.Icc m n ∩ A).card ∧ (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
        ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧ ∃ l ∈ Finset.Icc m n ∩ A, l ∈ L
    set S_L := S.filter isLow
    set S_H := S.filter (fun z => ¬ isLow z)
    have hsplit : S_L.card + S_H.card = S.card := Finset.card_filter_add_card_filter_not _
    -- Bound 1: `S_L.card ≤ (u + jMax + 1) * (jMax + 1)`
    have hSL_card : S_L.card ≤ (u + jMax + 1) * (jMax + 1) := by
      by_cases hne : (A ∩ L).Nonempty
      · set bmark := (A ∩ L).max' hne
        have hb_mem : bmark ∈ A ∩ L := Finset.max'_mem _ hne
        have hmap : ∀ z ∈ S_L,
            ∃ m n, (Finset.Icc m n ∩ A).card ≤ u + jMax ∧
              ((Finset.Icc m n ∩ A).filter (· > bmark)).card ≤ jMax ∧
              1 ≤ ((Finset.Icc m n ∩ A).filter (· > bmark)).card ∧
              1 ≤ (Finset.Icc m n ∩ A).card - ((Finset.Icc m n ∩ A).filter (· > bmark)).card ∧
              ∑ w ∈ Finset.Icc m n ∩ A, w = z := by
          intro z hz
          obtain ⟨hzS, m, n, _, _, hsum, l, hlW, hlL⟩ := Finset.mem_filter.mp hz
          set W := Finset.Icc m n ∩ A
          have hzT : z ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzS).1).1
          have hzN : z ≤ N := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hzT)).2
          have hWT_sub : W.filter (· > bmark) ⊆ T := by
            intro w hw; obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
            rcases Finset.mem_union.mp (hA_sub (Finset.mem_inter.mp hwW).2) with hwL | hwT
            · have := Finset.le_max' (A ∩ L) w (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwW).2, hwL⟩)
              omega
            · exact hwT
          have hWL_sub : W.filter (fun w => ¬ w > bmark) ⊆ L := by
            intro w hw; obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
            rcases Finset.mem_union.mp (hA_sub (Finset.mem_inter.mp hwW).2) with hwL | hwT
            · exact hwL
            · have := hL_lt_T bmark (Finset.mem_inter.mp hb_mem).2 w hwT; omega
          have hWT_sum : ∑ w ∈ W.filter (· > bmark), w ≤ N :=
            le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (by omega)
          have hWT_card : (W.filter (· > bmark)).card ≤ jMax :=
            card_le_jMax_of_sum_le hv hWT_sub hWT_sum
          have hWL_card : (W.filter (fun w => ¬ w > bmark)).card ≤ u :=
            le_trans (Finset.card_le_card hWL_sub) hL_card
          have hsplit_lr := Finset.card_filter_add_card_filter_not (s := W) (p := (· > bmark))
          have hWL_pos : 1 ≤ (W.filter (fun w => ¬ w > bmark)).card :=
            Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hlW, by
              have := Finset.le_max' (A ∩ L) l (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hlW).2, hlL⟩)
              omega⟩⟩
          have hWT_pos : 1 ≤ (W.filter (· > bmark)).card := by
            by_contra h0; push_neg at h0
            have hWsubL : W ⊆ L := by
              intro w hw
              by_cases hgt : w > bmark
              · have hcpos : 0 < (W.filter (· > bmark)).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hgt⟩⟩
                exact (not_lt_of_ge (Nat.le_of_lt_succ h0) hcpos).elim
              · exact hWL_sub (Finset.mem_filter.mpr ⟨hw, hgt⟩)
            have hsumL : ∑ w ∈ W, w ≤ ∑ x ∈ L, x := Finset.sum_le_sum_of_subset hWsubL
            have := hT_gt_step z hzT
            omega
          have hW_card_le : W.card ≤ u + jMax := by omega
          have hW_sub_le : 1 ≤ W.card - (W.filter (· > bmark)).card := by omega
          exact ⟨m, n, hW_card_le, hWT_card, hWT_pos, hW_sub_le, hsum⟩
        choose! gm gn hg_k hg_r hg_rp hg_lp hg_sum using hmap
        have hinj : ∀ z₁ ∈ S_L, ∀ z₂ ∈ S_L,
            ((Finset.Icc (gm z₁) (gn z₁) ∩ A).card, ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· > bmark)).card) =
            ((Finset.Icc (gm z₂) (gn z₂) ∩ A).card, ((Finset.Icc (gm z₂) (gn z₂) ∩ A).filter (· > bmark)).card) →
            z₁ = z₂ := by
          intro z₁ h1 z₂ h2 heq
          simp only [Prod.mk.injEq] at heq
          have hW := block_eq_of_cut (A := A) (cut := bmark)
            (k := (Finset.Icc (gm z₁) (gn z₁) ∩ A).card)
            (r := ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· > bmark)).card)
            rfl heq.1.symm rfl heq.2.symm (hg_rp z₁ h1) (hg_lp z₁ h1)
          rw [← hg_sum z₁ h1, ← hg_sum z₂ h2, hW]
        have hsub : S_L.image (fun z =>
            ((Finset.Icc (gm z) (gn z) ∩ A).card, ((Finset.Icc (gm z) (gn z) ∩ A).filter (· > bmark)).card)) ⊆
            Finset.range (u + jMax + 1) ×ˢ Finset.range (jMax + 1) := by
          intro p hp; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := hg_k z hz; omega),
            Finset.mem_range.mpr (by have := hg_r z hz; omega)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy),
          Finset.card_product, Finset.card_range, Finset.card_range] at hc
        exact hc
      · have hemp : S_L = ∅ := by
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz; obtain ⟨_, m, n, _, _, _, l, hlW, hlL⟩ := Finset.mem_filter.mp hz
          exact hne ⟨l, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hlW).2, hlL⟩⟩
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    -- Bound 2: `S_H.card ≤ |type1List| + jMax * jMax * (Rej (t - step)).card`
    have hSH_card : S_H.card ≤ (type1List rows split jMax).length + (jMax * jMax) * (Rej (t - step)).card := by
      have hwit_H : ∀ z ∈ S_H,
          ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
            (Finset.Icc m n ∩ A).card ≤ jMax ∧
            (Finset.Icc m n ∩ A) ⊆ T ∧
            (∀ w ∈ Finset.Icc m n ∩ A, w < z) ∧
            ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
            (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
              (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset N) := by
        intro z hz
        obtain ⟨hzS, hnotLow⟩ := Finset.mem_filter.mp hz
        have hzDel : z ∈ Y \ A := by
          have := Finset.mem_sdiff.mp (Finset.mem_filter.mp hzS).1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right L this.1, this.2⟩
        obtain ⟨m, n, hc2, hltz, hsum⟩ := hdel_wit z hzDel
        set W := Finset.Icc m n ∩ A
        have hWsubT : W ⊆ T := by
          intro w hw
          rcases Finset.mem_union.mp (hA_sub (Finset.mem_inter.mp hw).2) with hwL | hwT
          · exact (hnotLow ⟨m, n, hc2, hltz, hsum, w, hw, hwL⟩).elim
          · exact hwT
        have hzT : z ∈ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzS).1).1
        have hzN : z ≤ N := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hzT)).2
        have hcj : W.card ≤ jMax := card_le_jMax_of_sum_le hv hWsubT (by omega)
        have hne : W.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ⟨ha_lt, hw0_a⟩, _⟩ := unique_row_of_mem hv (hWsubT (Finset.min'_mem W hne))
        have ha_split : a < split := by
          by_contra hge; push_neg at hge
          have hbd := (row_strict_bounds (hall a ha_lt).1 (hall a ha_lt).2.1 hw0_a).1
          have hha := hhi a hge ha_lt
          have huda : 0 < (rows.getD a defaultRow).ud := (hall a ha_lt).1
          have hw0_half : N < 2 * W.min' hne := by
            have h1 : N * (rows.getD a defaultRow).ud ≤ 2 * (rows.getD a defaultRow).un * N := by
              calc _ = (rows.getD a defaultRow).ud * N := mul_comm _ _
                _ ≤ (2 * (rows.getD a defaultRow).un) * N := Nat.mul_le_mul_right N hha
            have h2 : 2 * (rows.getD a defaultRow).un * N < 2 * W.min' hne * (rows.getD a defaultRow).ud := by
              have := Nat.mul_lt_mul_of_pos_left hbd (by omega : 0 < 2); linarith
            exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
          have hsum_ge : 2 * W.min' hne ≤ ∑ w ∈ W, w := by
            have := Finset.card_nsmul_le_sum W id (W.min' hne) (fun w hw => Finset.min'_le W w hw)
            simp only [smul_eq_mul, id_eq] at this
            exact le_trans (Nat.mul_le_mul_right _ hc2) this
          omega
        exact ⟨a, m, n, ha_split, hc2, hcj, hWsubT, hltz, hsum, fun _ => hw0_a⟩
      let isCrossH (z : ℕ) : Prop :=
        ∃ a m n, a < split ∧ 2 ≤ (Finset.Icc m n ∩ A).card ∧
          (Finset.Icc m n ∩ A).card ≤ jMax ∧ (Finset.Icc m n ∩ A) ⊆ T ∧
          ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
          (∀ hne : (Finset.Icc m n ∩ A).Nonempty,
            (Finset.Icc m n ∩ A).min' hne ∈ (rows.getD a defaultRow).toFinset N) ∧
          ∃ w ∈ Finset.Icc m n ∩ A, (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w
      set H1 := S_H.filter isCrossH
      set H2 := S_H.filter (fun z => ¬ isCrossH z)
      have hHsplit : H1.card + H2.card = S_H.card := Finset.card_filter_add_card_filter_not _
      -- H1 ≤ |type1List|
      have hH1_map : ∀ z ∈ H1,
          ∃ a m n r, (a, (Finset.Icc m n ∩ A).card, r) ∈ type1List rows split jMax ∧
            ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧ 1 ≤ r ∧ r < (Finset.Icc m n ∩ A).card ∧
            ((Finset.Icc m n ∩ A).filter (· > (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd)).card = r := by
        intro z hz
        obtain ⟨hzSH, a, m, n, ha, hc2, hcj, hWsubT, hsum, hw0_fn, wHi, hwHi_W, hwHi_gt⟩ := Finset.mem_filter.mp hz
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
        have huda1 := (hall (a + 1) (by omega)).1
        have hL_lb : ∀ w ∈ W.filter (fun w => ¬ w > cut),
            (rows.getD a defaultRow).un * N < w * (rows.getD a defaultRow).ud := by
          intro w hw; obtain ⟨hwW, hwle⟩ := Finset.mem_filter.mp hw
          obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hWsubT hwW)
          have hab : a ≤ b := by
            by_contra hlt; push_neg at hlt
            exact (not_lt_of_ge (Finset.min'_le W w hwW)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
          have hba : b ≤ a := by
            by_contra hgt; push_neg at hgt; exact hwle (hgt_cut_of_row_gt hgt hb_lt hwb)
          have hba_eq : b = a := by omega
          subst hba_eq
          exact (row_strict_bounds huda (hall b (by omega)).2.1 hwb).1
        have hR_lb : ∀ w ∈ W.filter (fun w => ¬¬ w > cut),
            (rows.getD (a + 1) defaultRow).un * N < w * (rows.getD (a + 1) defaultRow).ud := by
          intro w hw; obtain ⟨hwW, hwgt⟩ := Finset.mem_filter.mp hw
          have hwgt' : cut < w := by omega
          obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hWsubT hwW)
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
          hL_ne (by simpa [not_not] using hR_ne)
          (show (W.filter (fun w => ¬ w > cut)).card = W.card - r by omega)
          (by have : W.filter (fun w => ¬¬ w > cut) = W.filter (· > cut) := by ext w; simp
              rw [this])
          hsum hL_lb hR_lb huda huda1
        have hzT := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzSH).1).1).1
        have hzN := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N hzT)).2
        have hlt1 : (W.card - r) * (rows.getD a defaultRow).un * (rows.getD (a + 1) defaultRow).ud +
            r * (rows.getD (a + 1) defaultRow).un * (rows.getD a defaultRow).ud <
            (rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud :=
          Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hsbd (by
            calc z * ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud)
                ≤ N * ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud) := Nat.mul_le_mul_right _ hzN
              _ = ((rows.getD a defaultRow).ud * (rows.getD (a + 1) defaultRow).ud) * N := mul_comm _ _))
        exact ⟨a, m, n, r, mem_type1List_iff.mpr ⟨ha, hc2, hcj, by
          unfold isType1; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hr_pos, hr_lt⟩, hlt1⟩⟩, hsum, hr_pos, hr_lt, rfl⟩
      choose! fa fm fn fr hfa_t1 hfa_sum hfa_rp hfa_rlt hfa_rc using hH1_map
      have hH1_inj : ∀ z₁ ∈ H1, ∀ z₂ ∈ H1,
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
      have hH1_card : H1.card ≤ (type1List rows split jMax).length := by
        have hsub : H1.image (fun z => (fa z, (Finset.Icc (fm z) (fn z) ∩ A).card, fr z)) ⊆
            (type1List rows split jMax).toFinset := by
          intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          exact List.mem_toFinset.mpr (hfa_t1 z hz)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (fun x hx y hy hxy => hH1_inj x hx y hy hxy)] at hc
        exact le_trans hc (List.toFinset_card_le _)
      -- H2 ≤ jMax * jMax * (Rej (t - step)).card
      have hH2_map : ∀ z ∈ H2,
          ∃ d' m n, d' ∈ Rej (t - step) ∧
            ∑ w ∈ Finset.Icc m n ∩ A, w = z ∧
            (Finset.Icc m n ∩ A).card ≤ jMax ∧
            1 ≤ ((Finset.Icc m n ∩ A).filter (· < d')).card ∧
            ((Finset.Icc m n ∩ A).filter (· < d')).card < (Finset.Icc m n ∩ A).card ∧
            ((Finset.Icc m n ∩ A).filter (· > d')).card =
              (Finset.Icc m n ∩ A).card - ((Finset.Icc m n ∩ A).filter (· < d')).card := by
        intro z hz
        obtain ⟨hzSH, hnc⟩ := Finset.mem_filter.mp hz
        obtain ⟨a, m, n, ha, hc2, hcj, hWsubT, hltz, hsum, hw0_fn⟩ := hwit_H z hzSH
        set W := Finset.Icc m n ∩ A
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        have hw0_a := hw0_fn hW_ne
        have hW_a : W ⊆ (rows.getD a defaultRow).toFinset N := by
          intro w hw
          by_cases hgt : (rows.getD a defaultRow).vn * N / (rows.getD a defaultRow).vd < w
          · exact (hnc ⟨a, m, n, ha, hc2, hcj, hWsubT, hsum, hw0_fn, w, hw, hgt⟩).elim
          · obtain ⟨b, ⟨hb_lt, hwb⟩, _⟩ := unique_row_of_mem hv (hWsubT hw)
            have hab : a ≤ b := by
              by_contra hlt; push_neg at hlt
              exact (not_lt_of_ge (Finset.min'_le W w hw)) (elem_lt_elem_of_row_lt hv hlt (by omega) hwb hw0_a)
            have hba : b ≤ a := by
              by_contra hgt'; push_neg at hgt'; exact hgt (hgt_cut_of_row_gt hgt' hb_lt hwb)
            have hba_eq : b = a := by omega
            subst hba_eq; exact hwb
        have hnot_pure : ¬ (∀ x ∈ (rows.getD a defaultRow).toFinset N,
            ∀ p ∈ W, ∀ q ∈ W, p ≤ x → x ≤ q → x ∈ W) := fun hp =>
          checkPureRows_sound hv hpure hplen hjp ha hW_a hp hc2 hcj hsum
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzSH).1).1).1
        push_neg at hnot_pure
        obtain ⟨d', hd'_a, p, hpW, q, hqW, hpd, hdq, hd'_nW⟩ := hnot_pure
        have hpd_lt : p < d' := by by_contra hle; exact hd'_nW (by rwa [show d' = p by omega])
        have hdq_lt : d' < q := by by_contra hle; exact hd'_nW (by rwa [show d' = q by omega])
        have hd'_nA : d' ∉ A := by
          intro hdA
          have hp1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hpW).1).1
          have hq2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hqW).1).2
          exact hd'_nW (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdA⟩)
        have hd'_T : d' ∈ T := Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), hd'_a⟩
        have hzt : z < t := (Finset.mem_filter.mp (Finset.mem_filter.mp hzSH).1).2
        have hsum_pq : p + q ≤ z := by
          rw [← hsum]
          have hsub_pq : ({p, q} : Finset ℕ) ⊆ W := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hne_pq : p ≠ q := by omega
          calc p + q = ∑ y ∈ ({p, q} : Finset ℕ), y := by rw [Finset.sum_pair hne_pq]
            _ ≤ ∑ y ∈ W, y := Finset.sum_le_sum_of_subset hsub_pq
        have hp_gt : step < p := hT_gt_step p (hWsubT hpW)
        have hd'_lt : d' < t - step := by omega
        have hR_eq : W.filter (· > d') = W.filter (fun w => ¬ w < d') := by
          ext w; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hw, hgt⟩; exact ⟨hw, by omega⟩
          · rintro ⟨hw, hng⟩
            refine ⟨hw, ?_⟩
            by_contra hle
            have hwd : w = d' := by omega
            subst hwd
            exact hd'_nA (Finset.mem_inter.mp hw).2
        have hsum_lr : (W.filter (· < d')).card + (W.filter (· > d')).card = W.card := by
          rw [hR_eq]; exact Finset.card_filter_add_card_filter_not _
        have hp_pos : 1 ≤ (W.filter (· < d')).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hpd_lt⟩⟩
        have hR_pos : 1 ≤ (W.filter (· > d')).card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqW, hdq_lt⟩⟩
        have hp_lt' : (W.filter (· < d')).card < W.card := by omega
        have hR_eq' : (W.filter (· > d')).card = W.card - (W.filter (· < d')).card := by omega
        exact ⟨d', m, n, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hd'_T, hd'_nA⟩, hd'_lt⟩,
          hsum, hcj, hp_pos, hp_lt', hR_eq'⟩
      choose! gd gm gn hgd_r hgd_sum hgd_k hgd_pp hgd_pl hgd_rc using hH2_map
      have hH2_inj : ∀ z₁ ∈ H2, ∀ z₂ ∈ H2,
          (gd z₁, (Finset.Icc (gm z₁) (gn z₁) ∩ A).card, ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card) =
          (gd z₂, (Finset.Icc (gm z₂) (gn z₂) ∩ A).card, ((Finset.Icc (gm z₂) (gn z₂) ∩ A).filter (· < gd z₂)).card) →
          z₁ = z₂ := by
        intro z₁ h1 z₂ h2 heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hd_eq, hk_eq, hp_eq⟩ := heq
        have hW := block_eq_of_cut (A := A) (cut := gd z₁)
          (k := (Finset.Icc (gm z₁) (gn z₁) ∩ A).card)
          (r := (Finset.Icc (gm z₁) (gn z₁) ∩ A).card - ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card)
          rfl hk_eq.symm (hgd_rc z₁ h1)
          (by
            have h2rc := hgd_rc z₂ h2
            rw [← hd_eq, ← hk_eq] at h2rc
            have hp_eq' : ((Finset.Icc (gm z₂) (gn z₂) ∩ A).filter (· < gd z₁)).card =
                          ((Finset.Icc (gm z₁) (gn z₁) ∩ A).filter (· < gd z₁)).card := by
              rw [hd_eq] at hp_eq ⊢; exact hp_eq.symm
            rw [hp_eq'] at h2rc; exact h2rc)
          (by have := hgd_pl z₁ h1; omega)
          (by have := hgd_pp z₁ h1; have := hgd_pl z₁ h1; omega)
        rw [← hgd_sum z₁ h1, ← hgd_sum z₂ h2, hW]
      have hH2_card : H2.card ≤ (jMax * jMax) * (Rej (t - step)).card := by
        have hsub : H2.image (fun z =>
            (gd z, (Finset.Icc (gm z) (gn z) ∩ A).card - 1,
             ((Finset.Icc (gm z) (gn z) ∩ A).filter (· < gd z)).card - 1)) ⊆
            Rej (t - step) ×ˢ (Finset.range jMax ×ˢ Finset.range jMax) := by
          intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          have hk := hgd_k z hz; have hp1 := hgd_pp z hz; have hp2 := hgd_pl z hz
          exact Finset.mem_product.mpr ⟨hgd_r z hz, Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (fun x hx y hy hxy => by
          simp only [Prod.mk.injEq] at hxy
          have hx1 := hgd_pp x hx; have hx2 := hgd_pl x hx
          have hy1 := hgd_pp y hy; have hy2 := hgd_pl y hy
          exact hH2_inj x hx y hy (by
            simp only [Prod.mk.injEq]
            refine ⟨hxy.1, ?_, ?_⟩ <;> omega))] at hc
        simp only [Finset.card_product, Finset.card_range] at hc
        nlinarith
      omega
    omega
  have hlev : ∀ i : ℕ, (Rej ((1 + i) * step)).card ≤ levBd B (jMax * jMax) i := by
    intro i
    induction i with
    | zero =>
      simp only [levBd, Nat.le_zero, Finset.card_eq_zero]
      ext z; simp only [Rej, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hzT, _⟩, hlt⟩
      have := hT_gt_step z hzT; omega
    | succ i ih =>
      have hr := hstep_rec ((1 + (i + 1)) * step)
      have heq : (1 + (i + 1)) * step - step = (1 + i) * step := by
        have : (1 + (i + 1)) * step = (1 + i) * step + step := by ring
        omega
      rw [heq] at hr
      simp only [levBd]
      nlinarith
  have hcov : N < (1 + (jMax + 1)) * step := by
    have h0ud := (hall 0 (by omega)).1
    have h0un_pos : 0 < r0.un := by
      by_contra h0; push_neg at h0
      have : r0.un = 0 := by omega
      rw [this, zero_mul] at h0bd
      exact (not_lt_of_ge h0bd) (hall 0 (by omega)).1
    have hq := Nat.div_add_mod (r0.un * N) r0.ud
    have hm : r0.un * N % r0.ud < r0.ud := Nat.mod_lt (r0.un * N) h0ud
    have hstep_mul : r0.un * N < (step + 1) * r0.ud := by
      have : r0.ud * step + r0.un * N % r0.ud = r0.un * N := hq
      have : (step + 1) * r0.ud = r0.ud * step + r0.ud := by ring
      omega
    have h1 : N * r0.ud ≤ (jMax + 1) * r0.un * N := by
      calc N * r0.ud = r0.ud * N := mul_comm _ _
        _ ≤ (r0.un * (jMax + 1)) * N := Nat.mul_le_mul_right N h0bd
        _ = (jMax + 1) * r0.un * N := by ring
    have h2 : (jMax + 2) * r0.ud ≤ r0.un * N :=
      le_trans hN_big (Nat.le_mul_of_pos_left N h0un_pos)
    have h3 : (jMax + 2) * r0.un * N < (jMax + 2) * (step + 1) * r0.ud := by
      have := Nat.mul_lt_mul_of_pos_left hstep_mul (by omega : 0 < jMax + 2); linarith
    have h4 : N * r0.ud < (1 + (jMax + 1)) * step * r0.ud := by linarith
    exact Nat.lt_of_mul_lt_mul_right h4
  have heq : T \ A = Rej ((1 + (jMax + 1)) * step) := by
    ext z
    constructor
    · intro hz
      have := (Finset.mem_Icc.mp (unionRows_subset_Icc hv N (Finset.mem_sdiff.mp hz).1)).2
      exact Finset.mem_filter.mpr ⟨hz, by omega⟩
    · intro hz; exact (Finset.mem_filter.mp hz).1
  rw [heq]
  exact hlev (jMax + 1)

/-! ## 3. Infinite Scale Construction & Upper Density Theorem -/

/-- Super-exponentially growing scale sequence `Nseq`. -/
def Nseq (ud0 jMax t1Len Rceil : ℕ) : ℕ → ℕ
  | 0 => (jMax + 2) * ud0 + Rceil + 1
  | t + 1 =>
    let Nprev := Nseq ud0 jMax t1Len Rceil t
    let err := scaleErrBd jMax t1Len Nprev + Rceil
    ud0 * (Nprev * Nprev + Nprev + 1) + (t + 1) * (err + 1) + (jMax + 2) * ud0 + 1

theorem erdos839_of_interval_cert {rows : List Row} {disc : List (ℕ × ℕ)} {split jMax Rceil : ℕ}
    (hlen_d : disc.length = rows.length)
    (hv : checkRowsValid rows split jMax = true)
    (hpure : checkPureRows rows split jMax = true)
    (hplen : ∀ r ∈ rows, r.p ≤ 16384)
    (hjp : ∀ i < split, jMax * (rows.getD i defaultRow).p ≤ 16384)
    (hdisc : (List.zip rows disc).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true)
    (hRceil : rowsRoundLoss rows disc ≤ (Rceil : ℝ))
    (hρ_pos : 0 < rowsDensity rows)
    (hρ_le1 : rowsDensity rows ≤ 1) :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Erdos839V2.SumOfConsecutiveFree a ∧
      rowsDensity rows ≤ Erdos839V2.upperDensity (Set.range a) := by
  classical
  obtain ⟨_, _, _, hall, h0bd, _, _, _, _⟩ := checkRowsValid_unpack hv
  set r0 := rows.getD 0 defaultRow
  set t1Len := (type1List rows split jMax).length
  set Ns := Nseq r0.ud jMax t1Len Rceil
  have h0ud : 0 < r0.ud := (hall 0 (by omega)).1
  have h0un : 0 < r0.un := by
    by_contra h0; push_neg at h0
    have : r0.un = 0 := by omega
    rw [this, zero_mul] at h0bd; omega
  have hNs_big : ∀ t, (jMax + 2) * r0.ud ≤ Ns t := by
    intro t; cases t with
    | zero => simp [Ns, Nseq]; omega
    | succ t => simp [Ns, Nseq]; omega
  have hNs_pos : ∀ t, 0 < Ns t := fun t => by have := hNs_big t; nlinarith
  have hNs_succ_gt : ∀ t, Ns t < Ns (t + 1) := by
    intro t
    have hstep : Ns (t + 1) = r0.ud * (Ns t * Ns t + Ns t + 1) + (t + 1) * (scaleErrBd jMax t1Len (Ns t) + Rceil + 1) + (jMax + 2) * r0.ud + 1 := rfl
    have : Ns t ≤ r0.ud * (Ns t * Ns t + Ns t + 1) := by nlinarith
    omega
  have hNs_mono : Monotone Ns := monotone_nat_of_le_succ (fun t => (hNs_succ_gt t).le)
  have hlt_Ns : ∀ t, t < Ns t := by
    intro t; induction t with
    | zero => exact hNs_pos 0
    | succ t ih => have := hNs_succ_gt t; omega
  have hdisc_i : ∀ i ∈ Finset.range rows.length,
      let r := rows.getD i defaultRow
      let b := disc.getD i (0, 0)
      checkDisc r.bits r.p r.k b.1 b.2 = true := by
    intro i hi; simp only [Finset.mem_range] at hi; simp only [List.all_eq_true] at hdisc
    have hz : (rows.getD i defaultRow, disc.getD i (0, 0)) ∈ List.zip rows disc := by
      rw [getD_eq_getElem' rows defaultRow hi, getD_eq_getElem' disc (0, 0) (by omega)]
      have hlenz : (List.zip rows disc).length = rows.length := by simp [hlen_d]
      have hmem := List.getElem_mem (l := List.zip rows disc) (n := i) (by rw [hlenz]; exact hi)
      simpa [List.getElem_zip] using hmem
    exact hdisc _ hz
  have hT_card_ge : ∀ t, rowsDensity rows * (Ns t : ℝ) - (Rceil : ℝ) ≤ ((unionRows rows (Ns t)).card : ℝ) := by
    intro t
    have hT_card : ((unionRows rows (Ns t)).card : ℝ) =
        ∑ i ∈ Finset.range rows.length, (((rows.getD i defaultRow).toFinset (Ns t)).card : ℝ) := by
      exact_mod_cast unionRows_card_eq_sum hv (Ns t)
    have h1 : rowsDensity rows * (Ns t : ℝ) - rowsRoundLoss rows disc ≤ ((unionRows rows (Ns t)).card : ℝ) := by
      rw [hT_card]; unfold rowsDensity rowsRoundLoss
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro i hi; simp only [Finset.mem_range] at hi
      exact Row.card_ge_real (hdisc_i i (Finset.mem_range.mpr hi)) (hall i hi).1 (hall i hi).2.1 (hall i hi).2.2.2.1 (Ns t)
    linarith
  -- Ground set up to scale `t`
  let Ysc (t : ℕ) : Finset ℕ := (Finset.Icc 1 (Ns t)).filter (fun x => ∃ s, x ∈ unionRows rows (Ns s))
  let Lset (t : ℕ) : Finset ℕ := Ysc t \ unionRows rows (Ns t)
  have hT_sub_Y : ∀ t, unionRows rows (Ns t) ⊆ Ysc t := fun t x hx =>
    Finset.mem_filter.mpr ⟨unionRows_subset_Icc hv (Ns t) hx, t, hx⟩
  have hY_eq : ∀ t, Ysc t = Lset t ∪ unionRows rows (Ns t) := fun t => by
    change _ = (Ysc t \ _) ∪ _; rw [Finset.sdiff_union_of_subset (hT_sub_Y t)]
  have hT_gt_prev : ∀ {s t x}, t < s → x ∈ unionRows rows (Ns s) → Ns t < x := by
    intro s t x hts hx
    obtain ⟨i, ⟨hi, hxi⟩, _⟩ := unique_row_of_mem hv hx
    have h1 := (row_strict_bounds (hall i hi).1 (hall i hi).2.1 hxi).1
    have hu := chain_u_le hv (Nat.zero_le i) hi
    have hmul : r0.un * Ns s < x * r0.ud := by
      have : r0.un * Ns s * (rows.getD i defaultRow).ud < x * r0.ud * (rows.getD i defaultRow).ud := by
        calc _ = (r0.un * (rows.getD i defaultRow).ud) * Ns s := by ring
          _ ≤ ((rows.getD i defaultRow).un * r0.ud) * Ns s := Nat.mul_le_mul_right _ hu
          _ = ((rows.getD i defaultRow).un * Ns s) * r0.ud := by ring
          _ < (x * (rows.getD i defaultRow).ud) * r0.ud := Nat.mul_lt_mul_of_pos_right h1 h0ud
          _ = _ := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    have hNs_ge : Ns (t + 1) ≤ Ns s := hNs_mono (by omega)
    have hbig : Ns t * r0.ud < r0.un * Ns (t + 1) := by
      have hsucc : r0.ud * (Ns t * Ns t + Ns t + 1) < Ns (t + 1) := by simp [Ns, Nseq]; omega
      calc Ns t * r0.ud = r0.ud * Ns t := mul_comm _ _
        _ ≤ r0.ud * (Ns t * Ns t + Ns t + 1) := Nat.mul_le_mul_left _ (by omega)
        _ < Ns (t + 1) := hsucc
        _ ≤ r0.un * Ns (t + 1) := Nat.le_mul_of_pos_left _ h0un
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hbig (le_trans (Nat.mul_le_mul_left _ hNs_ge) hmul.le))
  let Pb : ℕ → ℕ | 0 => 0 | t + 1 => Ns t
  have hL_lt_Pb : ∀ t x, x ∈ Lset t → x ≤ Pb t := by
    intro t x hx
    obtain ⟨hy, hnt⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_, s, hs⟩ := Finset.mem_filter.mp hy
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · cases t with
      | zero => omega
      | succ t =>
        exact le_trans (Finset.mem_Icc.mp (unionRows_subset_Icc hv (Ns s) hs)).2 (hNs_mono (by omega))
    · exact (hnt hs).elim
    · have := hT_gt_prev hgt hs
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
      omega
  have hL_card : ∀ t, (Lset t).card ≤ Pb t := by
    intro t
    have hsub : Lset t ⊆ Finset.Icc 1 (Pb t) := fun x hx =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).1, hL_lt_Pb t x hx⟩
    have := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using this
  have hL_sum : ∀ t, (∑ l ∈ Lset t, l) * r0.ud < r0.un * Ns t := by
    intro t
    have h1 : ∑ l ∈ Lset t, l ≤ Pb t * Pb t := by
      calc ∑ l ∈ Lset t, l ≤ ∑ _l ∈ Lset t, Pb t := Finset.sum_le_sum (fun l hl => hL_lt_Pb t l hl)
        _ = (Lset t).card * Pb t := by simp
        _ ≤ Pb t * Pb t := Nat.mul_le_mul_right _ (hL_card t)
    cases t with
    | zero =>
      simp only [Pb, mul_zero, Nat.le_zero] at h1
      rw [h1, zero_mul]; exact Nat.mul_pos h0un (hNs_pos 0)
    | succ t =>
      have hsucc : r0.ud * (Ns t * Ns t + Ns t + 1) < Ns (t + 1) := by simp [Ns, Nseq]; omega
      calc (∑ l ∈ Lset (t + 1), l) * r0.ud
          ≤ (Ns t * Ns t) * r0.ud := Nat.mul_le_mul_right _ h1
        _ = r0.ud * (Ns t * Ns t) := mul_comm _ _
        _ < r0.ud * (Ns t * Ns t + Ns t + 1) := Nat.mul_lt_mul_of_pos_left (by omega) h0ud
        _ < Ns (t + 1) := hsucc
        _ ≤ r0.un * Ns (t + 1) := Nat.le_mul_of_pos_left _ h0un
  have hAg_card : ∀ t, rowsDensity rows * (Ns t : ℝ) - ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤
      ((greedySet (Ysc t)).card : ℝ) := by
    intro t
    have hLpos : ∀ l ∈ Lset t, 0 < l := fun l hl =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).1).1
    have hdel := single_scale_del_le hv hpure hplen hjp hLpos (hL_card t) (hL_sum t) (hNs_big t)
    rw [← hY_eq t] at hdel
    have hYpos : ∀ x ∈ Ysc t, 0 < x := fun x hx => (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hAg_sub : greedySet (Ysc t) ⊆ Ysc t := (greedySet_props hYpos).1
    have hT_inter : (unionRows rows (Ns t) ∩ greedySet (Ysc t)).card +
        (unionRows rows (Ns t) \ greedySet (Ysc t)).card = (unionRows rows (Ns t)).card :=
      Finset.card_inter_add_card_sdiff _ _
    have hle_Ag : (unionRows rows (Ns t) ∩ greedySet (Ysc t)).card ≤ (greedySet (Ysc t)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hT := hT_card_ge t
    have hdelR : ((unionRows rows (Ns t) \ greedySet (Ysc t)).card : ℝ) ≤ (scaleErrBd jMax t1Len (Pb t) : ℝ) := by
      exact_mod_cast hdel
    have hIR : ((unionRows rows (Ns t) ∩ greedySet (Ysc t)).card : ℝ) +
        ((unionRows rows (Ns t) \ greedySet (Ysc t)).card : ℝ) = ((unionRows rows (Ns t)).card : ℝ) := by
      exact_mod_cast hT_inter
    have hAR : ((unionRows rows (Ns t) ∩ greedySet (Ysc t)).card : ℝ) ≤ ((greedySet (Ysc t)).card : ℝ) := by
      exact_mod_cast hle_Ag
    push_cast; linarith
  -- Global set `Ainf`
  let Ainf : Set ℕ := {x | x ∈ greedySet (Ysc x)}
  have hmem_Ainf : ∀ {t x}, x ≤ Ns t → (x ∈ Ainf ↔ x ∈ greedySet (Ysc t)) := by
    intro t x hx
    apply greedySet_agree
    intro y hy
    have hxx : x ≤ Ns x := (hlt_Ns x).le
    simp only [Ysc, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, _⟩, hs⟩ => ⟨⟨h1, le_trans hy hx⟩, hs⟩,
           fun ⟨⟨h1, _⟩, hs⟩ => ⟨⟨h1, le_trans hy hxx⟩, hs⟩⟩
  have hAinf_pos : ∀ x ∈ Ainf, 1 ≤ x := by
    intro x hx
    have hpos : ∀ y ∈ Ysc x, 0 < y := fun y hy => (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hsub := (greedySet_props hpos).1 hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hsub).1).1
  have hAg_eq_inter : ∀ t, (Ainf ∩ Set.Iio (Ns t + 1)) = ↑(greedySet (Ysc t)) := by
    intro t; ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe]
    constructor
    · rintro ⟨hx, hlt⟩; exact (hmem_Ainf (by omega)).mp hx
    · intro hx
      have hpos : ∀ y ∈ Ysc t, 0 < y := fun y hy => (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((greedySet_props hpos).1 hx)).1).2
      exact ⟨(hmem_Ainf hle).mpr hx, by omega⟩
  have hAinf_inf : Ainf.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    by_contra hcon; push_neg at hcon
    have hsub : ∀ t, greedySet (Ysc t) ⊆ Finset.Icc 1 n := fun t x hx => by
      have h : x ∈ Ainf ∩ Set.Iio (Ns t + 1) := by
        rw [hAg_eq_inter t]; exact Finset.mem_coe.mpr hx
      exact Finset.mem_Icc.mpr ⟨hAinf_pos x h.1, hcon x h.1⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / rowsDensity rows)
    have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans (div_pos one_pos hρ_pos) hK
    have hK_inv : 1 / (K : ℝ) < rowsDensity rows := by
      have := (div_lt_iff₀ hρ_pos).mp hK
      exact (div_lt_iff₀ hKpos).mpr (by linarith)
    set t := max (2 * K * (n + 1)) 2
    have ht1 : 1 ≤ t := by omega
    have hcard_le : ((greedySet (Ysc t)).card : ℝ) ≤ (n : ℝ) := by
      have hc := Finset.card_le_card (hsub t)
      have hc' : (greedySet (Ysc t)).card ≤ n := by simpa [Nat.card_Icc] using hc
      exact_mod_cast hc'
    have herr_le : t * (scaleErrBd jMax t1Len (Pb t) + Rceil + 1) ≤ Ns t := by
      cases t with
      | zero => omega
      | succ m =>
        have : (m + 1) * (scaleErrBd jMax t1Len (Ns m) + Rceil + 1) ≤ Ns (m + 1) := by
          simp [Ns, Nseq]; omega
        exact this
    have herr_leR : (t : ℝ) * ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤ (Ns t : ℝ) := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_left t (Nat.le_succ _)) herr_le)
    have hNs_ge_t : (t : ℝ) ≤ (Ns t : ℝ) := by exact_mod_cast (hlt_Ns t).le
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hgap : (1 : ℝ) / (2 * K) ≤ rowsDensity rows - 1 / (t : ℝ) := by
      have ht_ge : (2 * K : ℝ) ≤ (t : ℝ) := by
        have : 2 * K ≤ t := by
          have : 2 * K * 1 ≤ 2 * K * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          exact le_trans (by omega) (le_max_left _ _)
        exact_mod_cast this
      have h1t : 1 / (t : ℝ) ≤ 1 / (2 * K) := one_div_le_one_div_of_le (by positivity) ht_ge
      have hhalf : (1 : ℝ) / (2 * K) + 1 / (2 * K) = 1 / (K : ℝ) := by field_simp; ring
      linarith
    have herr_div : ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤ (1 / (t : ℝ)) * (Ns t : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ ht_posR]; linarith
    have hlow := hAg_card t
    have hge_big : (n + 1 : ℝ) ≤ (1 / (2 * (K : ℝ))) * (t : ℝ) := by
      have ht_ge : 2 * K * (n + 1) ≤ t := le_max_left _ _
      have ht_geR : (2 * (K : ℝ)) * ((n : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast ht_ge
      have h2K : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      calc (n + 1 : ℝ) = (1 / (2 * (K : ℝ))) * ((2 * (K : ℝ)) * (n + 1)) := by field_simp
        _ ≤ (1 / (2 * (K : ℝ))) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_geR (by positivity)
    have hchain1 : (1 / (2 * (K : ℝ))) * (t : ℝ) ≤ (rowsDensity rows - 1 / (t : ℝ)) * (Ns t : ℝ) :=
      mul_le_mul hgap hNs_ge_t (by positivity) (by linarith [show (0 : ℝ) < 1 / (2 * (K : ℝ)) by positivity])
    linarith
  let aseq : ℕ → ℕ := Nat.nth (fun x => x ∈ Ainf)
  have hmono : StrictMono aseq := Nat.nth_strictMono hAinf_inf
  have hmem : ∀ n, aseq n ∈ Ainf := Nat.nth_mem_of_infinite hAinf_inf
  have hrange : Set.range aseq = Ainf := Nat.range_nth_of_infinite hAinf_inf
  have hscf : Erdos839V2.SumOfConsecutiveFree aseq := by
    intro i j k hjk hki hEq
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · rw [Finset.Icc_self, Finset.sum_singleton] at hEq
      have := hmono.injective hEq; omega
    · have hle_i : aseq i ≤ Ns (aseq i) := (hlt_Ns _).le
      have hpos : ∀ y ∈ Ysc (aseq i), 0 < y := fun y hy => (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      have hcsf := (greedySet_props hpos).2.1
      have hwin : Finset.Icc (aseq j) (aseq k) ∩ greedySet (Ysc (aseq i)) = (Finset.Icc j k).image aseq := by
        ext y; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have hy_le : y ≤ Ns (aseq i) := le_trans h2 (le_trans (hmono hki).le hle_i)
          have hyA : y ∈ Ainf := (hmem_Ainf hy_le).mpr h3
          rw [← hrange] at hyA; obtain ⟨l, rfl⟩ := hyA
          exact ⟨l, ⟨hmono.le_iff_le.mp h1, hmono.le_iff_le.mp h2⟩, rfl⟩
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          have hlt_l : aseq l < aseq i := hmono (by omega)
          exact ⟨⟨hmono.monotone h1, hmono.monotone h2⟩, (hmem_Ainf (le_trans hlt_l.le hle_i)).mp (hmem l)⟩
      have hcard : 2 ≤ (Finset.Icc (aseq j) (aseq k) ∩ greedySet (Ysc (aseq i))).card := by
        rw [hwin, Finset.card_image_of_injective _ hmono.injective, Nat.card_Icc]; omega
      have hsum : ∑ a ∈ Finset.Icc (aseq j) (aseq k) ∩ greedySet (Ysc (aseq i)), a = aseq i := by
        rw [hwin, Finset.sum_image (fun x _ y _ h => hmono.injective h)]; exact hEq.symm
      exact hcsf _ _ hcard (by rw [hsum]; exact (hmem_Ainf hle_i).mp (hmem i))
  refine ⟨aseq, fun n => hAinf_pos _ (hmem n), hmono, hscf, ?_⟩
  unfold Erdos839V2.upperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfreq : ∃ᶠ b in Filter.atTop,
      rowsDensity rows - ε ≤ Erdos839V2.partialDensity (Set.range aseq) Set.univ b := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
    set t := max (max a T) 1
    have ht1 : 1 ≤ t := le_max_right _ _
    have hta : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have htT : T ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨Ns t + 1, le_trans hta (by have := hlt_Ns t; omega), ?_⟩
    unfold Erdos839V2.partialDensity
    have h1 : ((Set.range aseq ∩ Set.univ) ∩ Set.Iio (Ns t + 1) : Set ℕ) = ↑(greedySet (Ysc t)) := by
      simp only [Set.inter_univ, hrange]; exact hAg_eq_inter t
    have h2 : (Set.univ ∩ Set.Iio (Ns t + 1) : Set ℕ) = ↑(Finset.range (Ns t + 1)) := by
      ext x; simp
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
    have hlow := hAg_card t
    have herr_le : (t : ℝ) * ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤ (Ns t : ℝ) := by
      cases ht_eq : t with
      | zero => rw [ht_eq] at ht1; omega
      | succ m =>
        exact_mod_cast (show (m + 1) * (scaleErrBd jMax t1Len (Ns m) + Rceil) ≤ Ns (m + 1) by
          simp [Ns, Nseq]; nlinarith)
    have hNs_posR : (0 : ℝ) < (Ns t + 1 : ℕ) := by positivity
    rw [le_div_iff₀ hNs_posR]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    have htε : (2 : ℝ) < (t : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hT
      have : (T : ℝ) ≤ t := by exact_mod_cast htT
      nlinarith
    have hNs_ge_t : (t : ℝ) ≤ (Ns t : ℝ) := by exact_mod_cast (hlt_Ns t).le
    have herr_eps : ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤ (ε / 2) * (Ns t : ℝ) := by
      have hdiv : ((scaleErrBd jMax t1Len (Pb t) + Rceil : ℕ) : ℝ) ≤ (Ns t : ℝ) / t :=
        (le_div_iff₀ ht0).mpr (by linarith)
      have h1t : (1 : ℝ) / t ≤ ε / 2 := (div_le_iff₀ ht0).mpr (by linarith)
      calc _ ≤ (Ns t : ℝ) / t := hdiv
        _ = (1 / t) * (Ns t : ℝ) := by ring
        _ ≤ (ε / 2) * (Ns t : ℝ) := mul_le_mul_of_nonneg_right h1t (Nat.cast_nonneg _)
    have hhalf : (1 : ℝ) ≤ (ε / 2) * (Ns t : ℝ) := by nlinarith
    push_cast; nlinarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun b : ℕ => Erdos839V2.partialDensity (Set.range aseq) Set.univ b) :=
    Filter.isBoundedUnder_of ⟨1, fun b => by
      unfold Erdos839V2.partialDensity
      have hfin : (Set.univ ∩ Set.Iio b : Set ℕ).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      have hle := Set.ncard_le_ncard (s := (Set.range aseq ∩ Set.univ) ∩ Set.Iio b)
        (t := Set.univ ∩ Set.Iio b) (fun x hx => ⟨Set.mem_univ x, hx.2⟩) hfin
      exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)⟩
  have := Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

end Erdos839Interval
