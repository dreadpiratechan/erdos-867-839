import Mathlib
/-! # Erdos 867 - consecutive-sum-free sets of density 13837/25200 (Lean formalization)

Blueprint: `problems/0867/README.md` (nodes N1..N6).  Human proof of the construction by agent rsib; this file is
its machine-checked formalization (night 2026-10-23, agent lean867).

**Main results** (all axiom-checked: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`):

* `erdos867_density_13837_25200` : `∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
  (13837 / 25200 : ℝ) * N - C ≤ A.card`;
* `coppersmith_phillips_lower_bound'`, `lower_bound'`, `freud'`, `erdos_867'` : the shapes of the upstream
  `erdos_867.variants.{coppersmith_phillips_lower_bound, lower_bound, freud}` (13/24, 1/2, 19/36) and of
  `erdos_867` itself (`False ↔ ∃ C, ...`), as corollaries.

`ConsecutiveSumFree` is copied VERBATIM from the upstream formal-conjectures file
`FormalConjectures/ErdosProblems/867.lean` (commit c83a94d, 2026-10-22; Apache-2.0, Formal Conjectures
Authors), where it lives in namespace `Erdos867`; the vendored upstream is not a dependency of this library,
so the transfer to the upstream names is by textual identity of the definition and of the statements.

The construction: `G = 420` cells of width `w = 10080 q`, emitter residue table `Etab` on cells `53..209`
(`Q = 24`), the whole top half, and `A = GREEDY(X_0)`.

* N1 `greedy_csf`, `greedy_rejected` : the greedy set is consecutive-sum-free, with a window witness for each
  rejected element.
* N2 `pure_window`, `window_sum_mem_Tset` : sums of consecutive elements of a periodic set `D = {x | x % Q ∈ E}`.
* N3 `C1` : the (C1) consistency of the table, by `decide +kernel` (8 chunks).
* N4 `sum_FcntB`, `sum_Etab`, `ExplSet_card`, `Xem_card`, `X0_card` : (C3), the exact density.
* N5 `pure_of_noDefect`, `rejected_cases`, `card_le_markers`, `N5` : defect pairs and the counting lemma 4'
  (a bound `111847680` independent of `w`, not the README's `4073937`).
* N6 `main_count`, `erdos867_density_13837_25200` : `|A| >= 2324616 q - 111847680` for `w = 10080 q`, then all `N`. -/

namespace Erdos867Night
open Finset

/-- A finite set of naturals `A = {a_1 < ... < a_t}` is *consecutive-sum-free* if it has no solutions to
`a_i + a_{i+1} + ... + a_j ∈ A` with `i < j`; equivalently, whenever an interval `[m,n]` contains at least two
elements of `A`, the sum of the elements of `A` lying in `[m,n]` is not itself an element of `A`.
(Verbatim from upstream formal-conjectures c83a94d, `FormalConjectures/ErdosProblems/867.lean`.) -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-! ## N1: the greedy lemma -/

/-- `IsConsSum S x`: `x` is the sum of a window of at least two consecutive elements of `S`
(a window is `S ∩ [m,n]`). -/
def IsConsSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ S).card ∧ ∑ a ∈ Finset.Icc m n ∩ S, a = x

open Classical in
/-- `greedyBelow X n`: the elements `< n` kept by the greedy scan of `X` (scan upward; keep a positive `x ∈ X`
unless `x` is the sum of at least two consecutive kept elements). -/
noncomputable def greedyBelow (X : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      if n ∈ X ∧ 0 < n ∧ ¬ IsConsSum (greedyBelow X n) n then insert n (greedyBelow X n)
      else greedyBelow X n

/-- the keep-predicate of the greedy scan -/
def Keep (X : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ X ∧ 0 < x ∧ ¬ IsConsSum (greedyBelow X x) x

theorem mem_greedyBelow (X : Finset ℕ) (n x : ℕ) :
    x ∈ greedyBelow X n ↔ x < n ∧ Keep X x := by
  classical
  induction n with
  | zero => simp [greedyBelow]
  | succ n ih =>
    by_cases hx : x = n
    · subst hx
      by_cases hc : x ∈ X ∧ 0 < x ∧ ¬ IsConsSum (greedyBelow X x) x
      · simp [greedyBelow, hc, Keep]
      · have hnot : x ∉ greedyBelow X x := fun h => by
          have := (ih.mp h).1
          omega
        simp only [greedyBelow, hc, if_false, Keep]
        simp [hnot]
    · have hne : x ≠ n := hx
      have : x ∈ greedyBelow X (n + 1) ↔ x ∈ greedyBelow X n := by
        simp only [greedyBelow]
        split_ifs <;> simp [hne]
      rw [this, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem greedyBelow_subset_X (X : Finset ℕ) (n : ℕ) : greedyBelow X n ⊆ X := fun x hx =>
  ((mem_greedyBelow X n x).mp hx).2.1

theorem pos_of_mem_greedyBelow (X : Finset ℕ) (n x : ℕ) (hx : x ∈ greedyBelow X n) : 0 < x :=
  ((mem_greedyBelow X n x).mp hx).2.2.1

/-- A sum of at least two positive naturals exceeds each summand. -/
theorem lt_sum_of_two_le_card (W : Finset ℕ) (hpos : ∀ a ∈ W, 0 < a) (hc : 2 ≤ W.card) {a : ℕ}
    (ha : a ∈ W) : a < ∑ b ∈ W, b := by
  have h1 : (W.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  have h2 : 0 < ∑ b ∈ W.erase a, b :=
    Finset.sum_pos (fun b hb => hpos b (Finset.mem_of_mem_erase hb)) h1
  rw [← Finset.add_sum_erase W (fun b => b) ha]
  omega

/-- For `x ≤ n`, the kept elements below `x` are the kept elements below `n` that are `< x`. -/
theorem greedyBelow_eq_filter (X : Finset ℕ) {x n : ℕ} (h : x ≤ n) :
    greedyBelow X x = (greedyBelow X n).filter (· < x) := by
  ext y
  simp only [Finset.mem_filter, mem_greedyBelow]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

/-- **N1 (greedy lemma, part 1).** For any finite `X` of positive naturals bounded by `N`, the greedy subset
`A = greedyBelow X (N+1)` is a subset of `X` and is consecutive-sum-free. -/
theorem greedy_csf (X : Finset ℕ) (N : ℕ) (hX : ∀ x ∈ X, x ≤ N) :
    greedyBelow X (N + 1) ⊆ X ∧ ConsecutiveSumFree (greedyBelow X (N + 1)) := by
  refine ⟨greedyBelow_subset_X X _, ?_⟩
  intro m n hcard hmem
  set A := greedyBelow X (N + 1) with hA
  set W := Finset.Icc m n ∩ A with hW
  set s := ∑ a ∈ W, a with hs
  have hpos : ∀ a ∈ W, 0 < a := fun a ha =>
    pos_of_mem_greedyBelow X _ a (Finset.mem_inter.mp ha).2
  have hsA : s < N + 1 ∧ Keep X s := (mem_greedyBelow X _ s).mp hmem
  apply hsA.2.2.2
  refine ⟨m, n, ?_, ?_⟩
  · have : Finset.Icc m n ∩ greedyBelow X s = W := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_Icc, hW, hA, mem_greedyBelow]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        have := hX a (greedyBelow_subset_X X _ ((mem_greedyBelow X s a).mpr ⟨h2, h3⟩))
        omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        have := lt_sum_of_two_le_card W hpos hcard
          (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr h1, (mem_greedyBelow X _ a).mpr ⟨h2, h3⟩⟩)
        exact this
    rw [this]; exact hcard
  · have : Finset.Icc m n ∩ greedyBelow X s = W := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_Icc, hW, hA, mem_greedyBelow]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        have := hX a (greedyBelow_subset_X X _ ((mem_greedyBelow X s a).mpr ⟨h2, h3⟩))
        omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        exact lt_sum_of_two_le_card W hpos hcard
          (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr h1, (mem_greedyBelow X _ a).mpr ⟨h2, h3⟩⟩)
    rw [this]


/-- **N1 (greedy lemma, part 2).** Every positive `x ∈ X`, `x ≤ N`, that the greedy scan rejects is the sum of a
window of at least two consecutive kept elements, all of them below `x`. -/
theorem greedy_rejected (X : Finset ℕ) (N : ℕ) {x : ℕ} (hxX : x ∈ X) (hx0 : 0 < x) (hxN : x ≤ N)
    (hrej : x ∉ greedyBelow X (N + 1)) :
    ∃ m n : ℕ, n < x ∧ 2 ≤ (Finset.Icc m n ∩ greedyBelow X (N + 1)).card ∧
      ∑ a ∈ Finset.Icc m n ∩ greedyBelow X (N + 1), a = x := by
  have hnk : ¬ Keep X x := fun hk => hrej ((mem_greedyBelow X _ x).mpr ⟨by omega, hk⟩)
  have hcons : IsConsSum (greedyBelow X x) x := by
    by_contra h
    exact hnk ⟨hxX, hx0, h⟩
  obtain ⟨m, n, h2, hs⟩ := hcons
  have heq : Finset.Icc m n ∩ greedyBelow X x =
      Finset.Icc m (min n (x - 1)) ∩ greedyBelow X (N + 1) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_Icc, mem_greedyBelow]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by omega⟩, by omega, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by omega⟩, by omega, h4⟩
  rw [heq] at h2 hs
  exact ⟨m, min n (x - 1), by omega, h2, hs⟩



/-! ## N2: the pure-window lemma (Lemma 3)

`D = {x | x % Q ∈ E}` is the `Q`-periodic set with residue list `E` (every entry `< Q`).  A *window of `D`*
is `D ∩ [a,b]`, i.e. consecutive elements of `D`.  We compute its sum modulo `j * Q` (`j` = its size) as one
of finitely many explicit numbers `Tset Q E j`, independent of where the window sits.  This is the content of
Lemma 3 of the blueprint (`T_j(E)`; here indexed by all starting points `a < Q`, which gives the same set of
residues as the starting points `r_s ∈ E`, since the window starting at `a` equals the one starting at the
next element of `D`). -/

/-- fuel-bounded search: the least `y ≥ a` with `y % Q ∈ E`, provided one exists in `[a, a + fuel)`. -/
def nextAux (Q : ℕ) (E : List ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | f + 1, a => if a % Q ∈ E then a else nextAux Q E f (a + 1)

/-- the least element of `D` that is `≥ a` (searching `Q` candidates; correct when `E` has an entry `< Q`). -/
def nextD (Q : ℕ) (E : List ℕ) (a : ℕ) : ℕ := nextAux Q E Q a

/-- sum of the `j` smallest elements of `D` that are `≥ a` -/
def firstSum (Q : ℕ) (E : List ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, j + 1 => nextD Q E a + firstSum Q E (nextD Q E a + 1) j

/-- `T_j(E)` as a list of residues mod `j * Q` (starting points `a < Q`). -/
def Tset (Q : ℕ) (E : List ℕ) (j : ℕ) : List ℕ :=
  (List.range Q).map (fun a => firstSum Q E a j % (j * Q))

theorem exists_in_window {Q : ℕ} {E : List ℕ} (hQ : 0 < Q) {e : ℕ} (he : e ∈ E) (heQ : e < Q) (a : ℕ) :
    ∃ y, a ≤ y ∧ y < a + Q ∧ y % Q ∈ E := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < Q ∧ a = Q * q + r :=
    ⟨a / Q, a % Q, Nat.mod_lt a hQ, (Nat.div_add_mod a Q).symm⟩
  by_cases h : r ≤ e
  · refine ⟨e + Q * q, by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heQ]; exact he
  · refine ⟨e + Q * (q + 1), ?_, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [Nat.mul_add]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heQ]; exact he

theorem nextAux_spec {Q : ℕ} {E : List ℕ} : ∀ (f a : ℕ), (∃ y, a ≤ y ∧ y < a + f ∧ y % Q ∈ E) →
    a ≤ nextAux Q E f a ∧ nextAux Q E f a % Q ∈ E ∧
      ∀ y, a ≤ y → y % Q ∈ E → nextAux Q E f a ≤ y := by
  intro f
  induction f with
  | zero => rintro a ⟨y, h1, h2, _⟩; omega
  | succ f ih =>
    intro a ⟨y, h1, h2, h3⟩
    by_cases h : a % Q ∈ E
    · have e : nextAux Q E (f + 1) a = a := by simp [nextAux, h]
      rw [e]
      exact ⟨le_refl _, h, fun z hz _ => hz⟩
    · have e : nextAux Q E (f + 1) a = nextAux Q E f (a + 1) := by simp [nextAux, h]
      rw [e]
      have hy : a + 1 ≤ y := by
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; exact absurd h3 h
        · omega
      obtain ⟨i1, i2, i3⟩ := ih (a + 1) ⟨y, hy, by omega, h3⟩
      refine ⟨by omega, i2, fun z hz hzE => i3 z ?_ hzE⟩
      rcases Nat.eq_or_lt_of_le hz with e | e
      · subst e; exact absurd hzE h
      · omega

theorem nextD_spec {Q : ℕ} {E : List ℕ} (hQ : 0 < Q) {e : ℕ} (he : e ∈ E) (heQ : e < Q) (a : ℕ) :
    a ≤ nextD Q E a ∧ nextD Q E a % Q ∈ E ∧ ∀ y, a ≤ y → y % Q ∈ E → nextD Q E a ≤ y :=
  nextAux_spec Q a (exists_in_window hQ he heQ a)

theorem nextAux_shift {Q : ℕ} {E : List ℕ} : ∀ (f a : ℕ),
    nextAux Q E f (a + Q) = nextAux Q E f a + Q := by
  intro f
  induction f with
  | zero => intro a; simp [nextAux]
  | succ f ih =>
    intro a
    have hm : (a + Q) % Q = a % Q := Nat.add_mod_right a Q
    simp only [nextAux, hm]
    by_cases h : a % Q ∈ E
    · simp [h]
    · simp only [h, if_false]
      rw [show a + Q + 1 = a + 1 + Q by omega]
      exact ih (a + 1)

theorem nextD_shift {Q : ℕ} {E : List ℕ} (a : ℕ) : nextD Q E (a + Q) = nextD Q E a + Q :=
  nextAux_shift Q a

theorem firstSum_shift {Q : ℕ} {E : List ℕ} : ∀ (j a : ℕ),
    firstSum Q E (a + Q) j = firstSum Q E a j + j * Q := by
  intro j
  induction j with
  | zero => intro a; simp [firstSum]
  | succ j ih =>
    intro a
    simp only [firstSum, nextD_shift]
    rw [show nextD Q E a + Q + 1 = nextD Q E a + 1 + Q by omega, ih]
    rw [Nat.succ_mul]; omega

theorem firstSum_shift_mul {Q : ℕ} {E : List ℕ} (j r : ℕ) : ∀ q : ℕ,
    firstSum Q E (r + Q * q) j = firstSum Q E r j + (j * Q) * q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + Q * (q + 1) = (r + Q * q) + Q by ring, firstSum_shift, ih]
    ring

theorem firstSum_mod {Q : ℕ} {E : List ℕ} (j a : ℕ) :
    firstSum Q E a j % (j * Q) = firstSum Q E (a % Q) j % (j * Q) := by
  conv_lhs => rw [← Nat.mod_add_div a Q, firstSum_shift_mul]
  exact Nat.add_mul_mod_self_left _ _ _

/-- the sum of a window of `D` starting at (or after) `a` is the sum of the `j` smallest elements `≥ a`. -/
theorem sum_window {Q : ℕ} {E : List ℕ} (hQ : 0 < Q) {e : ℕ} (he : e ∈ E) (heQ : e < Q) :
    ∀ (j a b : ℕ), ((Finset.Icc a b).filter (fun x => x % Q ∈ E)).card = j →
      ∑ x ∈ (Finset.Icc a b).filter (fun x => x % Q ∈ E), x = firstSum Q E a j := by
  intro j
  induction j with
  | zero =>
    intro a b h
    rw [Finset.card_eq_zero] at h
    simp [h, firstSum]
  | succ j ih =>
    intro a b h
    set W := (Finset.Icc a b).filter (fun x => x % Q ∈ E) with hW
    have hne : W.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨y, hy⟩ := hne
    rw [hW, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨s1, s2, s3⟩ := nextD_spec hQ he heQ a
    set x := nextD Q E a with hx
    have hxy : x ≤ y := s3 y hy.1.1 hy.2
    have hxW : x ∈ W := by
      rw [hW, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨s1, by omega⟩, s2⟩
    have hW' : W = insert x ((Finset.Icc (x + 1) b).filter (fun x => x % Q ∈ E)) := by
      ext z
      simp only [hW, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := s3 z h1 h3
        by_cases hzx : z = x
        · left; exact hzx
        · right; exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨s1, by omega⟩, s2⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    have hxn : x ∉ (Finset.Icc (x + 1) b).filter (fun x => x % Q ∈ E) := by
      simp [Finset.mem_filter, Finset.mem_Icc]
    have hcard : ((Finset.Icc (x + 1) b).filter (fun x => x % Q ∈ E)).card = j := by
      have := h
      rw [hW', Finset.card_insert_of_notMem hxn] at this
      omega
    rw [hW', Finset.sum_insert hxn, ih (x + 1) b hcard]
    rfl

/-- **N2 (pure-window lemma, periodic form).** The sum of `j ≥ 1` consecutive elements of
`D = {x | x % Q ∈ E}`, taken modulo `j * Q`, lies in the finite list `Tset Q E j`, wherever the window sits. -/
theorem window_sum_mem_Tset {Q : ℕ} {E : List ℕ} (hQ : 0 < Q) (hE : ∀ e ∈ E, e < Q) {a b j : ℕ}
    (hj : 1 ≤ j) (hcard : ((Finset.Icc a b).filter (fun x => x % Q ∈ E)).card = j) :
    (∑ x ∈ (Finset.Icc a b).filter (fun x => x % Q ∈ E), x) % (j * Q) ∈ Tset Q E j := by
  have hne : ((Finset.Icc a b).filter (fun x => x % Q ∈ E)).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨y, hy⟩ := hne
  have hyE : y % Q ∈ E := (Finset.mem_filter.mp hy).2
  rw [sum_window hQ hyE (hE _ hyE) j a b hcard, firstSum_mod]
  unfold Tset
  exact List.mem_map.mpr ⟨a % Q, List.mem_range.mpr (Nat.mod_lt a hQ), rfl⟩

/-- **N2 (Lemma 3 in cell form).** `X` agrees with `D` on the cell `[lo, hi)`; a window `X ∩ [a,b]` of `j ≥ 1`
elements all lying in the cell has `j * lo ≤ sum`, `sum + j ≤ j * hi`, and sum mod `j * Q` in `Tset Q E j`. -/
theorem pure_window {Q : ℕ} {E : List ℕ} (hQ : 0 < Q) (hE : ∀ e ∈ E, e < Q) {X : Finset ℕ} {lo hi : ℕ}
    (hlh : lo < hi) (hX : ∀ x, lo ≤ x → x < hi → (x ∈ X ↔ x % Q ∈ E)) {a b j : ℕ} (hj : 1 ≤ j)
    (hcard : (Finset.Icc a b ∩ X).card = j) (hcell : ∀ x ∈ Finset.Icc a b ∩ X, lo ≤ x ∧ x < hi) :
    j * lo ≤ ∑ x ∈ Finset.Icc a b ∩ X, x ∧ (∑ x ∈ Finset.Icc a b ∩ X, x) + j ≤ j * hi ∧
      (∑ x ∈ Finset.Icc a b ∩ X, x) % (j * Q) ∈ Tset Q E j := by
  have heq : Finset.Icc a b ∩ X =
      (Finset.Icc (max a lo) (min b (hi - 1))).filter (fun x => x % Q ∈ E) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      have hc := hcell x (Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩)
      exact ⟨⟨max_le h1 hc.1, le_min h2 (by omega)⟩, (hX x hc.1 hc.2).mp h3⟩
    · intro ⟨⟨h1, h2⟩, h3⟩
      have h1' := max_le_iff.mp h1
      have h2' := le_min_iff.mp h2
      exact ⟨⟨h1'.1, h2'.1⟩, (hX x h1'.2 (by omega)).mpr h3⟩
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.card_nsmul_le_sum (Finset.Icc a b ∩ X) (fun x => x) lo
      (fun x hx => (hcell x hx).1)
    simpa [hcard, mul_comm] using this
  · have := Finset.sum_le_card_nsmul (Finset.Icc a b ∩ X) (fun x => x) (hi - 1)
      (fun x hx => by have := (hcell x hx).2; show x ≤ hi - 1; omega)
    simp only [hcard, smul_eq_mul] at this
    have h2 : j * (hi - 1) + j = j * hi := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  · rw [heq] at hcard ⊢
    exact window_sum_mem_Tset hQ hE hj hcard

/-! ## N3: the residue table and (C1)

Table of the construction `G = 420`, `Q = 24`, `c_0 = 53`
(`problems/0867/data/construction_G420_Q24_c53.json`; the band boundaries are the README's).  Cell `c` is
`[c*w, (c+1)*w)`; `Etab c` is the residue list `E_c` of the emitter cell `c`, `53 ≤ c < 210`. -/

/-- residue sets `E_c` (band table of `construction_G420_Q24_c53.json`) -/
def Etab (c : ℕ) : List ℕ :=
  if c < 53 then [] else
  if c < 56 then [6, 18] else
  if c < 60 then [] else
  if c < 70 then [0, 3, 6, 12, 15, 18] else
  if c < 80 then [0, 6, 9, 18, 21] else
  if c < 84 then [6, 9, 12, 18, 21] else
  if c < 105 then List.range 24 else
  if c < 120 then [3, 6, 9, 15, 18, 21] else
  if c < 126 then [6, 15, 21] else
  if c < 140 then [1, 2, 4, 8, 10, 11, 13, 14, 16, 20, 22, 23] else
  if c < 168 then [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23] else
  if c < 210 then [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] else []

theorem Etab_ge {c : ℕ} (hc : 210 ≤ c) : Etab c = [] := by
  unfold Etab
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

theorem Etab_lt (c : ℕ) : ∀ e ∈ Etab c, e < 24 := by
  by_cases hc : c < 210
  · exact (by decide +kernel : ∀ c ∈ List.range 210, ∀ e ∈ Etab c, e < 24) c (List.mem_range.mpr hc)
  · rw [Etab_ge (by omega)]; intro e he; simp at he

/-- the (C1) statement at a single emitter cell `c` -/
def C1P (c : ℕ) : Prop :=
  0 < (Etab c).length → ∀ j ∈ List.range' 2 6, ∀ t ∈ Tset 24 (Etab c) j,
    ∀ k ∈ List.range' (j * c) j, 53 ≤ k → k < 210 → t % 24 ∉ Etab k

instance (c : ℕ) : Decidable (C1P c) := by unfold C1P; infer_instance

theorem C1_chunk0 : ∀ c ∈ List.range' 53 20, C1P c := by decide +kernel

theorem C1_chunk1 : ∀ c ∈ List.range' 73 20, C1P c := by decide +kernel

theorem C1_chunk2 : ∀ c ∈ List.range' 93 20, C1P c := by decide +kernel

theorem C1_chunk3 : ∀ c ∈ List.range' 113 20, C1P c := by decide +kernel

theorem C1_chunk4 : ∀ c ∈ List.range' 133 20, C1P c := by decide +kernel

theorem C1_chunk5 : ∀ c ∈ List.range' 153 20, C1P c := by decide +kernel

theorem C1_chunk6 : ∀ c ∈ List.range' 173 20, C1P c := by decide +kernel

theorem C1_chunk7 : ∀ c ∈ List.range' 193 17, C1P c := by decide +kernel

/-- **N3: condition (C1)** (consistency of the emitter table).  For every emitter cell `c` with `E_c ≠ ∅`, every
window length `j ∈ [2,7]`, every cell `k ∈ [jc, jc+j-1]` that is an emitter cell, no element of `T_j(E_c)`
reduced mod 24 is in `E_k`.  Proved by kernel evaluation (`decide +kernel`; no `native_decide`). -/
theorem C1 : ∀ c ∈ List.range' 53 157, 0 < (Etab c).length →
    ∀ j ∈ List.range' 2 6, ∀ t ∈ Tset 24 (Etab c) j,
      ∀ k ∈ List.range' (j * c) j, 53 ≤ k → k < 210 → t % 24 ∉ Etab k := by
  intro c hc
  rw [List.mem_range'_1] at hc
  by_cases h0 : c < 73
  · exact C1_chunk0 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : c < 93
  · exact C1_chunk1 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : c < 113
  · exact C1_chunk2 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : c < 133
  · exact C1_chunk3 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : c < 153
  · exact C1_chunk4 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : c < 173
  · exact C1_chunk5 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : c < 193
  · exact C1_chunk6 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact C1_chunk7 c (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-! ### The construction's ground set `X_0` and the first use of (C1)+(N2) -/

/-- emitter part of `X_0` at cell width `w`: the `x ∈ [53 w, 210 w)` with `x mod 24 ∈ E_{⌊x/w⌋}`.
(The README's residue is `x mod Q`; for `Q ∣ w` this equals the in-cell offset residue.) -/
def Xem (w : ℕ) : Finset ℕ :=
  (Finset.Ico (53 * w) (210 * w)).filter (fun x => x % 24 ∈ Etab (x / w))

/-- the top half `[N/2, N)` with `N = 420 w` (the whole of it) -/
def Xtop (w : ℕ) : Finset ℕ := Finset.Ico (210 * w) (420 * w)

/-- the ground set `X_0` of the construction (the README's `X_0` also contains the single point `N`). -/
def X0 (w : ℕ) : Finset ℕ := Xem w ∪ Xtop w

/-- the construction: `A = GREEDY(X_0)`. -/
noncomputable def Aset (w : ℕ) : Finset ℕ := greedyBelow (X0 w) (420 * w + 1)

theorem X0_bounds (w : ℕ) : ∀ x ∈ X0 w, x ≤ 420 * w := by
  intro x hx
  simp only [X0, Xem, Xtop, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx
  omega

/-- `Aset w` is consecutive-sum-free and contained in `X_0` (N1 applied to the construction). -/
theorem Aset_csf (w : ℕ) : Aset w ⊆ X0 w ∧ ConsecutiveSumFree (Aset w) :=
  greedy_csf (X0 w) (420 * w) (X0_bounds w)

/-- On an emitter cell `c` (`53 ≤ c < 210`), `X_0` agrees with the periodic set `{x | x % 24 ∈ E_c}`. -/
theorem X0_on_cell {w c : ℕ} (hc1 : 53 ≤ c) (hc2 : c < 210) {x : ℕ}
    (hx1 : c * w ≤ x) (hx2 : x < (c + 1) * w) : x ∈ X0 w ↔ x % 24 ∈ Etab c := by
  have hdiv : x / w = c := Nat.div_eq_of_lt_le hx1 hx2
  have h53 : 53 * w ≤ x := le_trans (Nat.mul_le_mul_right w hc1) hx1
  have h210 : x < 210 * w := lt_of_lt_of_le hx2 (Nat.mul_le_mul_right w (by omega))
  simp only [X0, Xem, Xtop, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, hdiv]
  constructor
  · rintro (⟨_, h⟩ | h)
    · exact h
    · omega
  · intro h; left; exact ⟨⟨h53, h210⟩, h⟩

/-- **N2 + N3 combined (Consequence (a) of Lemma 3).**  The sum of a pure window — `j ∈ [2,7]` consecutive
elements of `X_0` all lying in one emitter cell — never lies in the emitter part of `X_0`. -/
theorem pure_window_not_in_Xem {w c j a b : ℕ} (hw : 0 < w) (hc1 : 53 ≤ c) (hc2 : c < 210)
    (hj2 : 2 ≤ j) (hj7 : j ≤ 7) (hcard : (Finset.Icc a b ∩ X0 w).card = j)
    (hcell : ∀ x ∈ Finset.Icc a b ∩ X0 w, c * w ≤ x ∧ x < (c + 1) * w) :
    (∑ x ∈ Finset.Icc a b ∩ X0 w, x) ∉ Xem w := by
  have hlh : c * w < (c + 1) * w := by nlinarith
  obtain ⟨hlo, hhi, hmem⟩ := pure_window (Q := 24) (E := Etab c) (by norm_num) (Etab_lt c) hlh
    (fun x h1 h2 => X0_on_cell hc1 hc2 h1 h2) (by omega : 1 ≤ j) hcard hcell
  set σ := ∑ x ∈ Finset.Icc a b ∩ X0 w, x with hσ
  -- E_c is nonempty: the window has an element
  have hnonempty : 0 < (Etab c).length := by
    have : (Finset.Icc a b ∩ X0 w).Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := this
    have hxc := hcell x hx
    have := (X0_on_cell hc1 hc2 hxc.1 hxc.2).mp (Finset.mem_inter.mp hx).2
    exact List.length_pos_of_mem this
  intro hσX
  simp only [Xem, Finset.mem_filter, Finset.mem_Ico] at hσX
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hσX
  have hk1 : j * c ≤ σ / w := by
    rw [Nat.le_div_iff_mul_le hw]; nlinarith
  have hk2 : σ / w < j * c + j := by
    rw [Nat.div_lt_iff_lt_mul hw]; nlinarith
  have hk53 : 53 ≤ σ / w := by
    rw [Nat.le_div_iff_mul_le hw]; exact hs1
  have hk210 : σ / w < 210 := by
    rw [Nat.div_lt_iff_lt_mul hw]; exact hs2
  have key := C1 c (List.mem_range'_1.mpr ⟨hc1, by omega⟩) hnonempty j
    (List.mem_range'_1.mpr ⟨hj2, by omega⟩) _ hmem (σ / w)
    (List.mem_range'_1.mpr ⟨hk1, hk2⟩) hk53 hk210
  apply key
  rw [Nat.mod_mod_of_dvd σ (Dvd.intro_left j rfl)]
  exact hs3

/-! ## N5: defect pairs (Lemma 4 / 4').

`IsSucc A a b`: `b` is the successor of `a` in `A`.  `DefectPair`: a successor pair of `A` that lies in two
different cells (T1), or whose gap contains a rejected element of `X` below `210 w` (T2; `X` = the ground
set).  Lemma 4: a window of `A` containing no defect pair is a *pure* window (one cell, and equal to
`X ∩ [min, max]`). -/

/-- `b` is the successor of `a` in `A` -/
def IsSucc (A : Finset ℕ) (a b : ℕ) : Prop := a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ z ∈ A, a < z → b ≤ z

/-- defect pair (T1: different cells; T2: a rejected emitter-range element of `X` in the gap) -/
def DefectPair (w : ℕ) (A X : Finset ℕ) (a b : ℕ) : Prop :=
  IsSucc A a b ∧ (a / w < b / w ∨ ∃ y ∈ X, y ∉ A ∧ y < 210 * w ∧ a < y ∧ y < b)

/-- **Lemma 4 (structure of defect-free windows).**  A finite `A`-convex set `s ⊆ A` (all but its last element
below `210 w`) with no defect pair lies in a single cell and contains every element of `X` between its
extremes. -/
theorem pure_of_noDefect {w : ℕ} {A X : Finset ℕ} (hw : 0 < w) (s : Finset ℕ) :
    s ⊆ A → (∀ u ∈ A, ∀ v ∈ s, ∀ v' ∈ s, v ≤ u → u ≤ v' → u ∈ s) →
    (∀ u ∈ s, ∀ v ∈ s, u < v → u < 210 * w) →
    (∀ a ∈ s, ∀ b ∈ s, ¬ DefectPair w A X a b) →
    (∀ u ∈ s, ∀ v ∈ s, u / w = v / w) ∧
      (∀ y ∈ X, ∀ u ∈ s, ∀ v ∈ s, u ≤ y → y ≤ v → y ∈ s) := by
  refine Finset.induction_on_max s ?_ ?_
  · intro _ _ _ _
    simp
  · intro b s hb ih h1 h2 h3 h4
    have hs1 : s ⊆ A := fun x hx => h1 (Finset.mem_insert_of_mem hx)
    have hs2 : ∀ u ∈ A, ∀ v ∈ s, ∀ v' ∈ s, v ≤ u → u ≤ v' → u ∈ s := by
      intro u hu v hv v' hv' h5 h6
      have := h2 u hu v (Finset.mem_insert_of_mem hv) v' (Finset.mem_insert_of_mem hv') h5 h6
      rcases Finset.mem_insert.mp this with h | h
      · have := hb v' hv'; omega
      · exact h
    have hs3 : ∀ u ∈ s, ∀ v ∈ s, u < v → u < 210 * w := fun u hu v hv =>
      h3 u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hs4 : ∀ a ∈ s, ∀ b' ∈ s, ¬ DefectPair w A X a b' := fun a ha b' hb' =>
      h4 a (Finset.mem_insert_of_mem ha) b' (Finset.mem_insert_of_mem hb')
    obtain ⟨ihA, ihB⟩ := ih hs1 hs2 hs3 hs4
    rcases s.eq_empty_or_nonempty with hs | hne
    · subst hs
      refine ⟨?_, ?_⟩
      · intro u hu v hv
        simp only [Finset.insert_empty, Finset.mem_singleton] at hu hv
        rw [hu, hv]
      · intro y hy u hu v hv huy hyv
        simp only [Finset.insert_empty, Finset.mem_singleton] at hu hv ⊢
        omega
    · set a := s.max' hne with ha
      have haS : a ∈ s := Finset.max'_mem s hne
      have hale : ∀ x ∈ s, x ≤ a := fun x hx => Finset.le_max' s x hx
      have hab : a < b := hb a haS
      have haS' : a ∈ insert b s := Finset.mem_insert_of_mem haS
      have hbS' : b ∈ insert b s := Finset.mem_insert_self b s
      have hsucc : IsSucc A a b := by
        refine ⟨hs1 haS, h1 hbS', hab, ?_⟩
        intro z hz haz
        by_contra hzb
        push_neg at hzb
        have := h2 z hz a haS' b hbS' haz.le hzb.le
        rcases Finset.mem_insert.mp this with h | h
        · omega
        · have := hale z h; omega
      have hnd := h4 a haS' b hbS'
      have hnd1 : ¬ (a / w < b / w) := fun h => hnd ⟨hsucc, Or.inl h⟩
      have hnd2 : ¬ ∃ y ∈ X, y ∉ A ∧ y < 210 * w ∧ a < y ∧ y < b := fun h => hnd ⟨hsucc, Or.inr h⟩
      have hcell : a / w = b / w := le_antisymm (Nat.div_le_div_right hab.le) (not_lt.mp hnd1)
      refine ⟨?_, ?_⟩
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with hu' | hu' <;> rcases Finset.mem_insert.mp hv with hv' | hv'
        · rw [hu', hv']
        · rw [hu', ← hcell]; exact ihA a haS v hv'
        · rw [hv', ← hcell]; exact ihA u hu' a haS
        · exact ihA u hu' v hv'
      · intro y hy u hu v hv huy hyv
        rcases Finset.mem_insert.mp hv with hv' | hv'
        · -- v = b
          by_cases hyb : y = b
          · rw [hyb]; exact hbS'
          have hyb' : y < b := lt_of_le_of_ne (by omega) hyb
          by_cases hya : y ≤ a
          · have hu' : u ∈ s := by
              rcases Finset.mem_insert.mp hu with h | h
              · omega
              · exact h
            exact Finset.mem_insert_of_mem (ihB y hy u hu' a haS huy hya)
          · exfalso
            push_neg at hya
            by_cases hyA : y ∈ A
            · have := hsucc.2.2.2 y hyA hya
              omega
            · apply hnd2
              refine ⟨y, hy, hyA, ?_, hya, hyb'⟩
              have h210 : a < 210 * w := h3 a haS' b hbS' hab
              have hc : a / w < 210 := (Nat.div_lt_iff_lt_mul hw).mpr (by linarith)
              have hc' : b / w < 210 := by rw [← hcell]; exact hc
              have := (Nat.div_lt_iff_lt_mul hw).mp hc'
              omega
        · have hu' : u ∈ s := by
            rcases Finset.mem_insert.mp hu with h | h
            · have := hb v hv'; omega
            · exact h
          exact Finset.mem_insert_of_mem (ihB y hy u hu' v hv' huy hyv)

/-! ### Counting windows through a marked element -/

/-- `WinOf A x a j p`: `x` is the sum of a window `A ∩ [m,n]` of size `j` that contains `a` and has exactly
`p` elements below `a`. -/
def WinOf (A : Finset ℕ) (x a j p : ℕ) : Prop :=
  ∃ m n : ℕ, a ∈ Finset.Icc m n ∩ A ∧ (Finset.Icc m n ∩ A).card = j ∧
    ((Finset.Icc m n ∩ A).filter (· < a)).card = p ∧ ∑ u ∈ Finset.Icc m n ∩ A, u = x

theorem window_split {A : Finset ℕ} {m n a : ℕ} (hma : m ≤ a) (han : a ≤ n) :
    (Finset.Icc m n ∩ A).filter (· < a) = A.filter (fun u => m ≤ u ∧ u < a) ∧
    (Finset.Icc m n ∩ A).filter (fun u => ¬ u < a) = A.filter (fun u => a ≤ u ∧ u ≤ n) := by
  constructor
  · ext u
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h3, h1, h4⟩
    · rintro ⟨h3, h1, h4⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · ext u
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h3, by omega, h2⟩
    · rintro ⟨h3, h1, h4⟩; exact ⟨⟨⟨by omega, h4⟩, h3⟩, by omega⟩

theorem winOf_unique {A : Finset ℕ} {x x' a j p : ℕ} (h : WinOf A x a j p) (h' : WinOf A x' a j p) :
    x = x' := by
  obtain ⟨m, n, ha, hc, hp, hs⟩ := h
  obtain ⟨m', n', ha', hc', hp', hs'⟩ := h'
  rw [Finset.mem_inter, Finset.mem_Icc] at ha ha'
  obtain ⟨⟨hma, han⟩, haA⟩ := ha
  obtain ⟨⟨hma', han'⟩, _⟩ := ha'
  obtain ⟨e1, e2⟩ := window_split (A := A) hma han
  obtain ⟨e1', e2'⟩ := window_split (A := A) hma' han'
  have hsplit : ∀ W : Finset ℕ, (W.filter (· < a)).card + (W.filter (fun u => ¬ u < a)).card = W.card :=
    fun W => Finset.card_filter_add_card_filter_not _
  have c1 := hsplit (Finset.Icc m n ∩ A)
  have c1' := hsplit (Finset.Icc m' n' ∩ A)
  rw [e1, e2] at c1
  rw [e1', e2'] at c1'
  rw [e1] at hp
  rw [e1'] at hp'
  -- lower parts
  have hL : A.filter (fun u => m ≤ u ∧ u < a) = A.filter (fun u => m' ≤ u ∧ u < a) := by
    rcases le_total m m' with h | h
    · have sub : A.filter (fun u => m' ≤ u ∧ u < a) ⊆ A.filter (fun u => m ≤ u ∧ u < a) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, by omega, hu.2.2⟩
      exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    · have sub : A.filter (fun u => m ≤ u ∧ u < a) ⊆ A.filter (fun u => m' ≤ u ∧ u < a) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, by omega, hu.2.2⟩
      exact Finset.eq_of_subset_of_card_le sub (by omega)
  have hU : A.filter (fun u => a ≤ u ∧ u ≤ n) = A.filter (fun u => a ≤ u ∧ u ≤ n') := by
    rcases le_total n n' with h | h
    · have sub : A.filter (fun u => a ≤ u ∧ u ≤ n) ⊆ A.filter (fun u => a ≤ u ∧ u ≤ n') := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.1, by omega⟩
      exact Finset.eq_of_subset_of_card_le sub (by omega)
    · have sub : A.filter (fun u => a ≤ u ∧ u ≤ n') ⊆ A.filter (fun u => a ≤ u ∧ u ≤ n) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.1, by omega⟩
      exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have hW : Finset.Icc m n ∩ A = Finset.Icc m' n' ∩ A := by
    rw [← Finset.filter_union_filter_not_eq (fun u => u < a) (Finset.Icc m n ∩ A),
      ← Finset.filter_union_filter_not_eq (fun u => u < a) (Finset.Icc m' n' ∩ A), e1, e2, e1', e2', hL, hU]
  rw [← hs, ← hs', hW]

/-- If every `x ∈ S` is the sum of a window (of size `< 8`) through a marked `a ∈ M`, then `|S| ≤ 64 |M|`. -/
theorem card_le_markers {A S M : Finset ℕ}
    (h : ∀ x ∈ S, ∃ a ∈ M, ∃ j, j < 8 ∧ ∃ p, p < 8 ∧ WinOf A x a j p) : S.card ≤ 64 * M.card := by
  choose! fa hfa fj hfj fp hfp hwin using h
  have : S.card ≤ (M ×ˢ (Finset.range 8 ×ˢ Finset.range 8)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (fa x, fj x, fp x))
    · intro x hx
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Finset.mem_coe, Set.mem_Iio]
      exact ⟨hfa x hx, hfj x hx, hfp x hx⟩
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      exact winOf_unique (hwin x hx) (by rw [h1, h2, h3]; exact hwin y hy)
  simpa [Finset.card_product, mul_comm, mul_assoc] using this

/-- Numerical facts about a window `W ⊆ A ⊆ X` of at least two elements with sum `x < 420 w`. -/
theorem win_facts {w : ℕ} {A X : Finset ℕ} (hw : 0 < w) (hAX : A ⊆ X) (hlo : ∀ x ∈ X, 53 * w ≤ x)
    {W : Finset ℕ} (hW : W ⊆ A) {x : ℕ} (hs : ∑ u ∈ W, u = x) (hx : x < 420 * w) (_hc : 2 ≤ W.card) :
    W.card ≤ 7 ∧ (∀ u ∈ W, ∀ v ∈ W, u ≠ v → u + v ≤ x) ∧ (∀ u ∈ W, ∀ v ∈ W, u < v → u < 210 * w) := by
  have h2 : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → u + v ≤ x := by
    intro u hu v hv huv
    have hp : u + v = ∑ z ∈ ({u, v} : Finset ℕ), z := (Finset.sum_pair (f := fun z : ℕ => z) huv).symm
    rw [← hs, hp]
    apply Finset.sum_le_sum_of_subset
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  refine ⟨?_, h2, ?_⟩
  · have := Finset.card_nsmul_le_sum W (fun u => u) (53 * w) (fun u hu => hlo u (hAX (hW hu)))
    simp only [smul_eq_mul, hs] at this
    by_contra hcon
    push_neg at hcon
    nlinarith
  · intro u hu v hv huv
    have := h2 u hu v hv (by omega)
    omega

/-- numeric facts used repeatedly -/
theorem win_lower {w : ℕ} {A X : Finset ℕ} (hAX : A ⊆ X) (hlo : ∀ x ∈ X, 53 * w ≤ x)
    {W : Finset ℕ} (hW : W ⊆ A) {x : ℕ} (hs : ∑ u ∈ W, u = x) (hc : 2 ≤ W.card) : 106 * w ≤ x := by
  have := Finset.card_nsmul_le_sum W (fun u => u) (53 * w) (fun u hu => hlo u (hAX (hW hu)))
  simp only [smul_eq_mul, hs] at this
  nlinarith

/-! ### Rejected elements: defect pair or pure window -/

/-- `x` is *explained* when it is a top element whose residue is a pure-window residue:
`x mod 24 j ∈ T_j(E_{⌊⌊x/w⌋/j⌋})` for some `j ∈ [2,7]` (this is `x mod P ∈ F_k` of the README, `k = ⌊x/w⌋`). -/
def Explained (w x : ℕ) : Prop :=
  210 * w ≤ x ∧ ∃ j, 2 ≤ j ∧ j ≤ 7 ∧ 0 < (Etab (x / w / j)).length ∧
    x % (j * 24) ∈ Tset 24 (Etab (x / w / j)) j

theorem X0_lo {w x : ℕ} (hx : x ∈ X0 w) : 53 * w ≤ x := by
  simp only [X0, Xem, Xtop, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx
  omega

theorem X0_lt {w x : ℕ} (hx : x ∈ X0 w) : x < 420 * w := by
  simp only [X0, Xem, Xtop, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx
  omega

theorem X0_top_of_not_Xem {w x : ℕ} (hx : x ∈ X0 w) (hn : x ∉ Xem w) : 210 * w ≤ x := by
  simp only [X0, Xtop, Finset.mem_union, Finset.mem_Ico] at hx
  rcases hx with h | h
  · exact absurd h hn
  · exact h.1

/-- the three conclusions of the pure-window lemma for `X_0` on an emitter cell -/
theorem pure_window_X0 {w c j a b : ℕ} (hw : 0 < w) (hc1 : 53 ≤ c) (hc2 : c < 210)
    (hj2 : 2 ≤ j) (hcard : (Finset.Icc a b ∩ X0 w).card = j)
    (hcell : ∀ x ∈ Finset.Icc a b ∩ X0 w, c * w ≤ x ∧ x < (c + 1) * w) :
    j * (c * w) ≤ ∑ x ∈ Finset.Icc a b ∩ X0 w, x ∧
      (∑ x ∈ Finset.Icc a b ∩ X0 w, x) + j ≤ j * ((c + 1) * w) ∧
      (∑ x ∈ Finset.Icc a b ∩ X0 w, x) % (j * 24) ∈ Tset 24 (Etab c) j := by
  have hlh : c * w < (c + 1) * w := by nlinarith
  exact pure_window (Q := 24) (E := Etab c) (by norm_num) (Etab_lt c) hlh
    (fun x h1 h2 => X0_on_cell hc1 hc2 h1 h2) (by omega : 1 ≤ j) hcard hcell

/-- **Lemma 4 (dichotomy for rejected elements).**  A rejected `x ∈ X_0` is the sum of a window of `A` that
either contains a defect pair, or is a pure window — in which case `x` is a top element and explained. -/
theorem rejected_cases {w x : ℕ} (hw : 0 < w) (hx : x ∈ X0 w) (hxA : x ∉ Aset w) :
    ∃ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ Aset w).card ∧ ∑ u ∈ Finset.Icc m n ∩ Aset w, u = x ∧
      ((∃ a ∈ Finset.Icc m n ∩ Aset w, ∃ a' ∈ Finset.Icc m n ∩ Aset w,
          DefectPair w (Aset w) (X0 w) a a') ∨ (x ∉ Xem w ∧ Explained w x)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by omega : 0 < 53 * w) (X0_lo hx)
  obtain ⟨m, n, hn, hcard, hsum⟩ :=
    greedy_rejected (X0 w) (420 * w) hx hx0 (X0_bounds w x hx) hxA
  have hcard : 2 ≤ (Finset.Icc m n ∩ Aset w).card := hcard
  have hsum : ∑ u ∈ Finset.Icc m n ∩ Aset w, u = x := hsum
  refine ⟨m, n, hcard, hsum, ?_⟩
  by_cases hdef : ∃ a ∈ Finset.Icc m n ∩ Aset w, ∃ a' ∈ Finset.Icc m n ∩ Aset w,
      DefectPair w (Aset w) (X0 w) a a'
  · exact Or.inl hdef
  right
  push_neg at hdef
  set W := Finset.Icc m n ∩ Aset w with hW
  have hWA : W ⊆ Aset w := Finset.inter_subset_right
  have hAX : Aset w ⊆ X0 w := (Aset_csf w).1
  obtain ⟨hc7, hpair, hlow⟩ := win_facts hw hAX (fun y hy => X0_lo hy) hWA hsum (X0_lt hx) hcard
  have hconv : ∀ u ∈ Aset w, ∀ v ∈ W, ∀ v' ∈ W, v ≤ u → u ≤ v' → u ∈ W := by
    intro u hu v hv v' hv' h1 h2
    have hv1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv).1)
    have hv2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hv').1)
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu⟩
  obtain ⟨hA, hB⟩ := pure_of_noDefect (A := Aset w) (X := X0 w) hw W hWA hconv hlow hdef
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  set a₀ := W.min' hne with ha₀def
  set b₀ := W.max' hne with hb₀def
  have ha₀ : a₀ ∈ W := Finset.min'_mem W hne
  have hb₀ : b₀ ∈ W := Finset.max'_mem W hne
  have hab : a₀ < b₀ := Finset.min'_lt_max'_of_card W (by omega)
  have ha₀low : a₀ < 210 * w := hlow a₀ ha₀ b₀ hb₀ hab
  have ha₀X : 53 * w ≤ a₀ := X0_lo (hAX (hWA ha₀))
  set c := a₀ / w with hc
  have hc1 : 53 ≤ c := (Nat.le_div_iff_mul_le hw).mpr ha₀X
  have hc2 : c < 210 := (Nat.div_lt_iff_lt_mul hw).mpr (by linarith)
  have hcellW : ∀ v ∈ W, c * w ≤ v ∧ v < (c + 1) * w := by
    intro v hv
    have hvc : v / w = c := (hA a₀ ha₀ v hv).symm
    exact ⟨(Nat.le_div_iff_mul_le hw).mp (le_of_eq hvc.symm),
      (Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩
  have hset : Finset.Icc a₀ b₀ ∩ X0 w = W := by
    ext y
    constructor
    · intro hy
      exact hB y (Finset.mem_inter.mp hy).2 a₀ ha₀ b₀ hb₀ (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).1).1
        (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).1).2
    · intro hy
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le W y hy, Finset.le_max' W y hy⟩,
        hAX (hWA hy)⟩
  have hcard' : (Finset.Icc a₀ b₀ ∩ X0 w).card = W.card := by rw [hset]
  have hcell' : ∀ y ∈ Finset.Icc a₀ b₀ ∩ X0 w, c * w ≤ y ∧ y < (c + 1) * w := by
    rw [hset]; exact hcellW
  have hnot := pure_window_not_in_Xem (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀) hw hc1 hc2
    hcard hc7 hcard' hcell'
  obtain ⟨hlo', hhi', hmem⟩ := pure_window_X0 (w := w) (c := c) (j := W.card) (a := a₀) (b := b₀)
    hw hc1 hc2 hcard hcard' hcell'
  rw [hset, hsum] at hnot hlo' hhi' hmem
  have hlen : 0 < (Etab c).length := by
    have h1 := hcellW a₀ ha₀
    exact List.length_pos_of_mem ((X0_on_cell hc1 hc2 h1.1 h1.2).mp (hAX (hWA ha₀)))
  have e : x / w / W.card = c := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt_le
    · have : c * (w * W.card) = W.card * (c * w) := by ring
      omega
    · have : (c + 1) * (w * W.card) = W.card * ((c + 1) * w) := by ring
      omega
  refine ⟨hnot, X0_top_of_not_Xem hx hnot, W.card, hcard, hc7, ?_, ?_⟩
  · rw [e]; exact hlen
  · rw [e]; exact hmem

/-! ### Lemma 4': counting the defect rejections -/

open Classical in
/-- T1 markers: elements of `A` whose successor lies in a later cell -/
noncomputable def M1 (w : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => ∃ a', IsSucc A a a' ∧ a / w < a' / w)

open Classical in
/-- T2 markers: elements of `A` with a rejected emitter-range element `< t` between them and their successor -/
noncomputable def M2 (w : ℕ) (A X : Finset ℕ) (t : ℕ) : Finset ℕ :=
  A.filter (fun a => ∃ a', IsSucc A a a' ∧ ∃ y ∈ X, y ∉ A ∧ y < t ∧ y < 210 * w ∧ a < y ∧ y < a')

open Classical in
/-- rejected elements of `X` below `t` and below `210 w` -/
noncomputable def Rej (w : ℕ) (A X : Finset ℕ) (t : ℕ) : Finset ℕ :=
  X.filter (fun y => y ∉ A ∧ y < t ∧ y < 210 * w)

theorem card_M1_le {w : ℕ} {A : Finset ℕ} (hw : 0 < w) (hA : ∀ a ∈ A, a < 420 * w) :
    (M1 w A).card ≤ 420 := by
  classical
  have : (M1 w A).card ≤ (Finset.range 420).card := by
    apply Finset.card_le_card_of_injOn (fun a => a / w)
    · intro a ha
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hw).mpr (by linarith [hA a ha'])))
    · intro a ha b hb hab
      obtain ⟨haA, a', hs, hlt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨hbA, b', hs', hlt'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      simp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : a' ≤ b := hs.2.2.2 b hbA h
        have := Nat.div_le_div_right (c := w) h1
        omega
      · have h1 : b' ≤ a := hs'.2.2.2 a haA h
        have := Nat.div_le_div_right (c := w) h1
        omega
  simpa using this

theorem card_M2_le {w t : ℕ} {A X : Finset ℕ} : (M2 w A X t).card ≤ (Rej w A X t).card := by
  classical
  have h : ∀ a ∈ M2 w A X t, ∃ a' y, IsSucc A a a' ∧ y ∈ Rej w A X t ∧ a < y ∧ y < a' := by
    intro a ha
    obtain ⟨haA, a', hs, y, hyX, hyA, hyt, hy210, hay, hya'⟩ := Finset.mem_filter.mp ha
    exact ⟨a', y, hs, Finset.mem_filter.mpr ⟨hyX, hyA, hyt, hy210⟩, hay, hya'⟩
  choose! fa' fy hs hy hay hya using h
  apply Finset.card_le_card_of_injOn fy
  · intro a ha; exact Finset.mem_coe.mpr (hy a (Finset.mem_coe.mp ha))
  · intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hbA : b ∈ A := (Finset.mem_filter.mp hb').1
      have h1 := (hs a ha').2.2.2 b hbA h
      have h2 := hya a ha'
      have h3 := hay b hb'
      omega
    · have haA : a ∈ A := (Finset.mem_filter.mp ha').1
      have h1 := (hs b hb').2.2.2 a haA h
      have h2 := hya b hb'
      have h3 := hay a ha'
      omega

theorem Rej_mono {w t t' : ℕ} {A X : Finset ℕ} (h : t ≤ t') : Rej w A X t ⊆ Rej w A X t' := by
  intro y hy
  obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyX, hyA, by omega, hy210⟩

theorem Aset_lt {w a : ℕ} (ha : a ∈ Aset w) : a < 420 * w := X0_lt ((Aset_csf w).1 ha)

/-- A rejected, unexplained `y` is the sum of a window through a marker (T1 or T2) of size `< 8`. -/
theorem rejected_marker {w y : ℕ} (hw : 0 < w) (hy : y ∈ X0 w) (hyA : y ∉ Aset w)
    (hne : ¬ Explained w y) :
    ∃ a ∈ Aset w, ∃ a', IsSucc (Aset w) a a' ∧
      (a / w < a' / w ∨ ∃ y' ∈ X0 w, y' ∉ Aset w ∧ y' < 210 * w ∧ a < y' ∧ y' < a' ∧ y' + 53 * w < y) ∧
      ∃ j, j < 8 ∧ ∃ p, p < 8 ∧ WinOf (Aset w) y a j p := by
  obtain ⟨m, n, hcard, hsum, hcases⟩ := rejected_cases hw hy hyA
  rcases hcases with ⟨a, haW, a', ha'W, hdp⟩ | ⟨_, hexp⟩
  swap
  · exact absurd hexp hne
  have hWA : Finset.Icc m n ∩ Aset w ⊆ Aset w := Finset.inter_subset_right
  have hAX : Aset w ⊆ X0 w := (Aset_csf w).1
  obtain ⟨hc7, hpair, _⟩ := win_facts hw hAX (fun y hy => X0_lo hy) hWA hsum (X0_lt hy) hcard
  have haA : a ∈ Aset w := (Finset.mem_inter.mp haW).2
  obtain ⟨hsucc, hT⟩ := hdp
  refine ⟨a, haA, a', hsucc, ?_, (Finset.Icc m n ∩ Aset w).card, by omega,
    ((Finset.Icc m n ∩ Aset w).filter (· < a)).card,
    lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega), m, n, haW, rfl, rfl, hsum⟩
  rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a'⟩
  · exact Or.inl h
  · right
    refine ⟨y', hy'X, hy'A, hy'210, hay', hy'a', ?_⟩
    have h1 := hpair a haW a' ha'W (by omega)
    have h2 := X0_lo (hAX haA)
    omega

open Classical in
/-- The set of rejected, unexplained elements. -/
noncomputable def BadSet (w : ℕ) : Finset ℕ :=
  (X0 w).filter (fun y => y ∉ Aset w ∧ ¬ Explained w y)

theorem rej_rec {w : ℕ} (hw : 0 < w) (t : ℕ) :
    (Rej w (Aset w) (X0 w) t).card ≤ 64 * (420 + (Rej w (Aset w) (X0 w) (t - 53 * w)).card) := by
  classical
  have hmark : (Rej w (Aset w) (X0 w) t).card ≤
      64 * (M1 w (Aset w) ∪ M2 w (Aset w) (X0 w) (t - 53 * w)).card := by
    apply card_le_markers
    intro y hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    have hne : ¬ Explained w y := fun h => by have := h.1; omega
    obtain ⟨a, haA, a', hsucc, hT, j, hj, p, hp, hwin⟩ := rejected_marker hw hyX hyA hne
    refine ⟨a, ?_, j, hj, p, hp, hwin⟩
    rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a', hy'y⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, y', hy'X, hy'A,
        by omega, hy'210, hay', hy'a'⟩)
  have hu : (M1 w (Aset w) ∪ M2 w (Aset w) (X0 w) (t - 53 * w)).card ≤
      (M1 w (Aset w)).card + (M2 w (Aset w) (X0 w) (t - 53 * w)).card := Finset.card_union_le _ _
  have h1 := card_M1_le hw (fun a ha => Aset_lt ha)
  have h2 := card_M2_le (w := w) (t := t - 53 * w) (A := Aset w) (X := X0 w)
  omega

/-- the level bounds: `f 0 = 0`, `f (i+1) = 64 (420 + f i)` -/
def lev : ℕ → ℕ
  | 0 => 0
  | i + 1 => 64 * (420 + lev i)

theorem rej_level {w : ℕ} (hw : 0 < w) : ∀ i : ℕ,
    (Rej w (Aset w) (X0 w) ((2 + i) * (53 * w))).card ≤ lev i := by
  intro i
  induction i with
  | zero =>
    simp only [lev, Nat.le_zero, Finset.card_eq_zero]
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    obtain ⟨hyX, hyA, hyt, hy210⟩ := Finset.mem_filter.mp hy
    obtain ⟨m, n, hcard, hsum, _⟩ := rejected_cases hw hyX hyA
    have hWA : Finset.Icc m n ∩ Aset w ⊆ Aset w := Finset.inter_subset_right
    have := win_lower ((Aset_csf w).1) (fun y hy => X0_lo hy) hWA hsum hcard
    omega
  | succ i ih =>
    have h := rej_rec hw ((2 + (i + 1)) * (53 * w))
    have e : (2 + (i + 1)) * (53 * w) - 53 * w = (2 + i) * (53 * w) := by
      have : (2 + (i + 1)) * (53 * w) = (2 + i) * (53 * w) + 53 * w := by ring
      omega
    rw [e] at h
    simp only [lev]
    calc _ ≤ _ := h
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **N5 (Lemma 4').**  For every cell width `w > 0`, the set of rejected elements of `X_0` that are not
explained by a pure window has at most `111847680` elements — a bound independent of `w`. -/
theorem N5 {w : ℕ} (hw : 0 < w) : (BadSet w).card ≤ 111847680 := by
  classical
  have hmark : (BadSet w).card ≤
      64 * (M1 w (Aset w) ∪ M2 w (Aset w) (X0 w) (210 * w)).card := by
    apply card_le_markers
    intro y hy
    obtain ⟨hyX, hyA, hne⟩ := Finset.mem_filter.mp hy
    obtain ⟨a, haA, a', hsucc, hT, j, hj, p, hp, hwin⟩ := rejected_marker hw hyX hyA hne
    refine ⟨a, ?_, j, hj, p, hp, hwin⟩
    rcases hT with h | ⟨y', hy'X, hy'A, hy'210, hay', hy'a', hy'y⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, a', hsucc, y', hy'X, hy'A,
        hy'210, hy'210, hay', hy'a'⟩)
  have hu := Finset.card_union_le (M1 w (Aset w)) (M2 w (Aset w) (X0 w) (210 * w))
  have h1 := card_M1_le hw (fun a ha => Aset_lt ha)
  have h2 := card_M2_le (w := w) (t := 210 * w) (A := Aset w) (X := X0 w)
  have h3 : (Rej w (Aset w) (X0 w) (210 * w)).card ≤ lev 2 := by
    refine le_trans (Finset.card_le_card (Rej_mono ?_)) (rej_level hw 2)
    nlinarith
  have h4 : lev 2 = 1747200 := by decide
  omega

/-! ## N4: the density computation (C3) -/

/-- `y ∈ F_k` of the README: `y mod (j*24) ∈ T_j(E_{⌊k/j⌋})` for some `j ∈ [2,7]` whose table `E_{⌊k/j⌋}` is
nonempty.  (The `0 < length` guard drops the terms the README omits; `Tset` of an empty table is junk.) -/
def pF (k y : ℕ) : Prop :=
  ∃ j ∈ Finset.Icc 2 7, 0 < (Etab (k / j)).length ∧ y % (j * 24) ∈ Tset 24 (Etab (k / j)) j

instance pF_dec (k : ℕ) : DecidablePred (pF k) := fun y => by unfold pF; infer_instance

/-- `|F_k|` -/
def Fcnt (k : ℕ) : ℕ := ((Finset.range 10080).filter (pF k)).card

/-- bitmask of a list of residues (computed by the kernel with GMP bit operations) -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun m t => m ||| (1 <<< t)) 0

theorem testBit_foldl (l : List ℕ) (m i : ℕ) :
    (l.foldl (fun m t => m ||| (1 <<< t)) m).testBit i = (m.testBit i || decide (i ∈ l)) := by
  induction l generalizing m with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h1 : i = t
    · subst h1; simp
    · have h1' : ¬ t = i := fun h => h1 h.symm
      simp [h1, h1']

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, testBit_foldl]

/-- bit `i` of `m` (written with `Nat.beq` so that the kernel evaluates it with GMP arithmetic only) -/
def bitB (m i : ℕ) : Bool := Nat.beq ((m >>> i) % 2) 1

theorem bitB_eq (m i : ℕ) : bitB m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bitB
  rw [Nat.shiftRight_eq_div_pow]
  generalize m / 2 ^ i % 2 = a
  by_cases h : a = 1
  · subst h; rfl
  · have : Nat.beq a 1 = false := by
      cases hb : Nat.beq a 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    simp [this, h]

/-- the `(modulus, mask)` pair of the term `j` of `F_k` -/
def jm (k j : ℕ) : ℕ × ℕ :=
  (j * 24, if 0 < (Etab (k / j)).length then maskOf (Tset 24 (Etab (k / j)) j) else 0)

/-- computable (kernel-friendly) form of `pF` -/
def pB (k y : ℕ) : Bool :=
  ((List.range' 2 6).map (jm k)).any (fun p => bitB p.2 (y % p.1))

theorem pB_iff (k y : ℕ) : pB k y = true ↔ pF k y := by
  simp only [pB, pF, List.any_eq_true, List.mem_map, List.mem_range'_1, Finset.mem_Icc, bitB_eq]
  constructor
  · rintro ⟨p, ⟨j, ⟨hj1, hj2⟩, rfl⟩, hp⟩
    refine ⟨j, ⟨hj1, by omega⟩, ?_⟩
    simp only [jm] at hp
    by_cases h : 0 < (Etab (k / j)).length
    · simp only [h, if_true, testBit_maskOf, decide_eq_true_eq] at hp
      exact ⟨h, hp⟩
    · simp [h] at hp
  · rintro ⟨j, ⟨hj1, hj2⟩, h, hm⟩
    refine ⟨jm k j, ⟨j, ⟨hj1, by omega⟩, rfl⟩, ?_⟩
    simp only [jm, h, if_true, testBit_maskOf, decide_eq_true_eq]
    exact hm

/-- kernel-computable `|F_k|` -/
def FcntB (k : ℕ) : ℕ := ((Finset.range 10080).filter (fun y => pB k y = true)).card

theorem Fcnt_eq (k : ℕ) : Fcnt k = FcntB k := by
  unfold Fcnt FcntB
  have : (Finset.range 10080).filter (pF k) = (Finset.range 10080).filter (fun y => pB k y = true) :=
    Finset.filter_congr (fun y _ => (pB_iff k y).symm)
  rw [this]

theorem jm_congr {k k' j : ℕ} (h : Etab (k / j) = Etab (k' / j)) : jm k j = jm k' j := by
  simp only [jm, h]

theorem FcntB_congr {k k' : ℕ} (h : ∀ j ∈ List.range' 2 6, Etab (k / j) = Etab (k' / j)) :
    FcntB k = FcntB k' := by
  have hp : ∀ y, pB k y = pB k' y := by
    intro y
    unfold pB
    rw [List.map_congr_left (fun j hj => jm_congr (h j hj))]
  unfold FcntB
  rw [Finset.filter_congr (fun y _ => by rw [hp y])]

theorem FcntB_block {lo hi v : ℕ} (hF : FcntB lo = v)
    (hE : ∀ k ∈ List.range' lo (hi - lo), ∀ j ∈ List.range' 2 6, Etab (k / j) = Etab (lo / j)) :
    ∑ k ∈ Finset.Ico lo hi, FcntB k = (hi - lo) * v := by
  rw [Finset.sum_congr rfl (g := fun _ => v)]
  · simp
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [← hF]
    exact FcntB_congr (hE k (List.mem_range'_1.mpr ⟨hk'.1, by omega⟩))

theorem FcntB_210 : FcntB 210 = 1400 := by decide +kernel

theorem FcntB_212 : FcntB 212 = 1400 := by decide +kernel

theorem FcntB_224 : FcntB 224 = 1400 := by decide +kernel

theorem FcntB_240 : FcntB 240 = 1050 := by decide +kernel

theorem FcntB_252 : FcntB 252 = 3360 := by decide +kernel

theorem FcntB_265 : FcntB 265 = 3360 := by decide +kernel

theorem FcntB_280 : FcntB 280 = 3360 := by decide +kernel

theorem FcntB_300 : FcntB 300 = 3360 := by decide +kernel

theorem FcntB_315 : FcntB 315 = 3360 := by decide +kernel

theorem FcntB_318 : FcntB 318 = 3360 := by decide +kernel

theorem FcntB_320 : FcntB 320 = 3360 := by decide +kernel

theorem FcntB_336 : FcntB 336 = 2856 := by decide +kernel

theorem FcntB_350 : FcntB 350 = 2520 := by decide +kernel

theorem FcntB_360 : FcntB 360 = 2520 := by decide +kernel

theorem FcntB_371 : FcntB 371 = 2520 := by decide +kernel

theorem FcntB_378 : FcntB 378 = 3080 := by decide +kernel

theorem FcntB_392 : FcntB 392 = 3080 := by decide +kernel

theorem FcntB_400 : FcntB 400 = 3080 := by decide +kernel

theorem FcntBlk_210 : ∑ k ∈ Finset.Ico 210 212, FcntB k = 2800 :=
  FcntB_block FcntB_210 (by decide +kernel)

theorem FcntBlk_212 : ∑ k ∈ Finset.Ico 212 224, FcntB k = 16800 :=
  FcntB_block FcntB_212 (by decide +kernel)

theorem FcntBlk_224 : ∑ k ∈ Finset.Ico 224 240, FcntB k = 22400 :=
  FcntB_block FcntB_224 (by decide +kernel)

theorem FcntBlk_240 : ∑ k ∈ Finset.Ico 240 252, FcntB k = 12600 :=
  FcntB_block FcntB_240 (by decide +kernel)

theorem FcntBlk_252 : ∑ k ∈ Finset.Ico 252 265, FcntB k = 43680 :=
  FcntB_block FcntB_252 (by decide +kernel)

theorem FcntBlk_265 : ∑ k ∈ Finset.Ico 265 280, FcntB k = 50400 :=
  FcntB_block FcntB_265 (by decide +kernel)

theorem FcntBlk_280 : ∑ k ∈ Finset.Ico 280 300, FcntB k = 67200 :=
  FcntB_block FcntB_280 (by decide +kernel)

theorem FcntBlk_300 : ∑ k ∈ Finset.Ico 300 315, FcntB k = 50400 :=
  FcntB_block FcntB_300 (by decide +kernel)

theorem FcntBlk_315 : ∑ k ∈ Finset.Ico 315 318, FcntB k = 10080 :=
  FcntB_block FcntB_315 (by decide +kernel)

theorem FcntBlk_318 : ∑ k ∈ Finset.Ico 318 320, FcntB k = 6720 :=
  FcntB_block FcntB_318 (by decide +kernel)

theorem FcntBlk_320 : ∑ k ∈ Finset.Ico 320 336, FcntB k = 53760 :=
  FcntB_block FcntB_320 (by decide +kernel)

theorem FcntBlk_336 : ∑ k ∈ Finset.Ico 336 350, FcntB k = 39984 :=
  FcntB_block FcntB_336 (by decide +kernel)

theorem FcntBlk_350 : ∑ k ∈ Finset.Ico 350 360, FcntB k = 25200 :=
  FcntB_block FcntB_350 (by decide +kernel)

theorem FcntBlk_360 : ∑ k ∈ Finset.Ico 360 371, FcntB k = 27720 :=
  FcntB_block FcntB_360 (by decide +kernel)

theorem FcntBlk_371 : ∑ k ∈ Finset.Ico 371 378, FcntB k = 17640 :=
  FcntB_block FcntB_371 (by decide +kernel)

theorem FcntBlk_378 : ∑ k ∈ Finset.Ico 378 392, FcntB k = 43120 :=
  FcntB_block FcntB_378 (by decide +kernel)

theorem FcntBlk_392 : ∑ k ∈ Finset.Ico 392 400, FcntB k = 24640 :=
  FcntB_block FcntB_392 (by decide +kernel)

theorem FcntBlk_400 : ∑ k ∈ Finset.Ico 400 420, FcntB k = 61600 :=
  FcntB_block FcntB_400 (by decide +kernel)

/-- **N4 (C3), top part:** `∑_{k ∈ [210,420)} |F_k| = 576744` (so the top mass is `9167/60`). -/
theorem sum_FcntB : ∑ k ∈ Finset.Ico 210 420, FcntB k = 576744 := by
  rw [← Finset.sum_Ico_consecutive _ (show 210 ≤ 212 by norm_num) (show 212 ≤ 420 by norm_num), FcntBlk_210,
    ← Finset.sum_Ico_consecutive _ (show 212 ≤ 224 by norm_num) (show 224 ≤ 420 by norm_num), FcntBlk_212,
    ← Finset.sum_Ico_consecutive _ (show 224 ≤ 240 by norm_num) (show 240 ≤ 420 by norm_num), FcntBlk_224,
    ← Finset.sum_Ico_consecutive _ (show 240 ≤ 252 by norm_num) (show 252 ≤ 420 by norm_num), FcntBlk_240,
    ← Finset.sum_Ico_consecutive _ (show 252 ≤ 265 by norm_num) (show 265 ≤ 420 by norm_num), FcntBlk_252,
    ← Finset.sum_Ico_consecutive _ (show 265 ≤ 280 by norm_num) (show 280 ≤ 420 by norm_num), FcntBlk_265,
    ← Finset.sum_Ico_consecutive _ (show 280 ≤ 300 by norm_num) (show 300 ≤ 420 by norm_num), FcntBlk_280,
    ← Finset.sum_Ico_consecutive _ (show 300 ≤ 315 by norm_num) (show 315 ≤ 420 by norm_num), FcntBlk_300,
    ← Finset.sum_Ico_consecutive _ (show 315 ≤ 318 by norm_num) (show 318 ≤ 420 by norm_num), FcntBlk_315,
    ← Finset.sum_Ico_consecutive _ (show 318 ≤ 320 by norm_num) (show 320 ≤ 420 by norm_num), FcntBlk_318,
    ← Finset.sum_Ico_consecutive _ (show 320 ≤ 336 by norm_num) (show 336 ≤ 420 by norm_num), FcntBlk_320,
    ← Finset.sum_Ico_consecutive _ (show 336 ≤ 350 by norm_num) (show 350 ≤ 420 by norm_num), FcntBlk_336,
    ← Finset.sum_Ico_consecutive _ (show 350 ≤ 360 by norm_num) (show 360 ≤ 420 by norm_num), FcntBlk_350,
    ← Finset.sum_Ico_consecutive _ (show 360 ≤ 371 by norm_num) (show 371 ≤ 420 by norm_num), FcntBlk_360,
    ← Finset.sum_Ico_consecutive _ (show 371 ≤ 378 by norm_num) (show 378 ≤ 420 by norm_num), FcntBlk_371,
    ← Finset.sum_Ico_consecutive _ (show 378 ≤ 392 by norm_num) (show 392 ≤ 420 by norm_num), FcntBlk_378,
    ← Finset.sum_Ico_consecutive _ (show 392 ≤ 400 by norm_num) (show 400 ≤ 420 by norm_num), FcntBlk_392,
    FcntBlk_400]
  norm_num

/-! ## Counting residue classes in blocks -/

/-- A `P`-periodic predicate has exactly `q * |{y < P : p y}|` solutions in any block of length `P * q`. -/
theorem card_filter_Ico_periodic (p : ℕ → Prop) [DecidablePred p] (P : ℕ) (hp : Function.Periodic p P) :
    ∀ q n : ℕ, ((Finset.Ico n (n + P * q)).filter p).card = q * ((Finset.range P).filter p).card := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
    intro n
    have h1 : Finset.Ico n (n + P * (q + 1)) =
        Finset.Ico n (n + P * q) ∪ Finset.Ico (n + P * q) (n + P * q + P) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      ring
    have h2 := Nat.filter_Ico_card_eq_of_periodic (n + P * q) P p hp
    rw [Nat.count_eq_card_filter_range] at h2
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint, ih, h2]
    · ring
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

/-- the residues of `E_c` in a block of length `w = 24 q` -/
theorem Etab_cell_card {w c : ℕ} (hw : 24 ∣ w) :
    ((Finset.Ico (c * w) ((c + 1) * w)).filter (fun x => x % 24 ∈ Etab c)).card =
      (w / 24) * (Etab c).toFinset.card := by
  obtain ⟨q, rfl⟩ := hw
  have hq : 24 * q / 24 = q := Nat.mul_div_cancel_left q (by norm_num)
  have hper : Function.Periodic (fun x => x % 24 ∈ Etab c) 24 := fun x => by
    simp only [Nat.add_mod_right]
  have e : (c + 1) * (24 * q) = c * (24 * q) + 24 * q := by ring
  have hfin : (Finset.range 24).filter (fun x => x % 24 ∈ Etab c) = (Etab c).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hx, h⟩
      rwa [Nat.mod_eq_of_lt hx] at h
    · intro h
      have hx := Etab_lt c x h
      exact ⟨hx, by rwa [Nat.mod_eq_of_lt hx]⟩
  rw [e, hq, card_filter_Ico_periodic _ 24 hper q (c * (24 * q)), hfin]

theorem Xem_card {w : ℕ} (hw : 24 ∣ w) (hw0 : 0 < w) :
    (Xem w).card = (w / 24) * ∑ c ∈ Finset.Ico 53 210, (Etab c).toFinset.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x / w) (t := Finset.Ico 53 210)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [← Etab_cell_card (c := c) hw]
    refine congrArg Finset.card ?_
    ext x
    simp only [Xem, Finset.mem_filter, Finset.mem_Ico] at hc ⊢
    constructor
    · rintro ⟨⟨_, h2⟩, hdiv⟩
      subst hdiv
      refine ⟨⟨(Nat.le_div_iff_mul_le hw0).mp le_rfl, (Nat.div_lt_iff_lt_mul hw0).mp (by omega)⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hdiv : x / w = c := Nat.div_eq_of_lt_le h1 h2
      refine ⟨⟨⟨le_trans (Nat.mul_le_mul_right w hc.1) h1,
        lt_of_lt_of_le h2 (Nat.mul_le_mul_right w (by omega))⟩, ?_⟩, hdiv⟩
      rw [hdiv]; exact h3
  · intro x hx
    have h1 : x ∈ Finset.Ico (53 * w) (210 * w) := (Finset.mem_filter.mp hx).1
    have h2 := Finset.mem_Ico.mp h1
    exact Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hw0).mpr h2.1, (Nat.div_lt_iff_lt_mul hw0).mpr h2.2⟩

theorem sum_Etab : ∑ c ∈ Finset.Ico 53 210, (Etab c).toFinset.card = 1868 := by decide +kernel

/-! ### The explained top elements -/

theorem pF_periodic (k : ℕ) : Function.Periodic (pF k) 10080 := by
  intro y
  have hmod : ∀ j ∈ Finset.Icc 2 7, (y + 10080) % (j * 24) = y % (j * 24) := by
    intro j hj
    have hd : j * 24 ∣ 10080 := by
      have := (by decide : ∀ j ∈ Finset.Icc 2 7, j * 24 ∣ 10080) j hj
      exact this
    obtain ⟨m, hm⟩ := hd
    rw [hm]
    exact Nat.add_mul_mod_self_left y (j * 24) m
  apply propext
  unfold pF
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, hj, h1, by rwa [hmod j hj] at h2⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨j, hj, h1, by rwa [← hmod j hj] at h2⟩

theorem explained_iff {w k x : ℕ} (hw0 : 0 < w) (hk : 210 ≤ k) (hxk : x / w = k) :
    Explained w x ↔ pF k x := by
  have hx : 210 * w ≤ x := by
    have := (Nat.le_div_iff_mul_le hw0).mp (by omega : 210 ≤ x / w)
    linarith
  unfold Explained pF
  rw [hxk]
  constructor
  · rintro ⟨_, j, h1, h2, h3, h4⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨j, hj, h3, h4⟩
    have := Finset.mem_Icc.mp hj
    exact ⟨hx, j, this.1, this.2, h3, h4⟩

open Classical in
/-- the explained top elements -/
noncomputable def ExplSet (w : ℕ) : Finset ℕ := (Xtop w).filter (fun x => Explained w x)

theorem ExplSet_card {q : ℕ} (hq : 0 < q) :
    (ExplSet (10080 * q)).card = q * ∑ k ∈ Finset.Ico 210 420, Fcnt k := by
  classical
  set w := 10080 * q with hw
  have hw0 : 0 < w := by omega
  unfold ExplSet
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x / w) (t := Finset.Ico 210 420)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hfib : ((Xtop w).filter (fun x => Explained w x)).filter (fun x => x / w = k) =
        (Finset.Ico (k * w) (k * w + 10080 * q)).filter (pF k) := by
      ext x
      simp only [Xtop, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        subst h4
        refine ⟨⟨(Nat.le_div_iff_mul_le hw0).mp le_rfl, ?_⟩, (explained_iff hw0 hk'.1 rfl).mp h3⟩
        have := (Nat.div_lt_iff_lt_mul hw0).mp (Nat.lt_succ_self (x / w))
        nlinarith [this, hw]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hdiv : x / w = k := by
          apply Nat.div_eq_of_lt_le h1
          nlinarith [h2, hw]
        refine ⟨⟨⟨?_, ?_⟩, (explained_iff hw0 hk'.1 hdiv).mpr h3⟩, hdiv⟩
        · calc 210 * w ≤ k * w := Nat.mul_le_mul_right w hk'.1
            _ ≤ x := h1
        · calc x < k * w + 10080 * q := h2
            _ ≤ k * w + w := by omega
            _ = (k + 1) * w := by ring
            _ ≤ 420 * w := Nat.mul_le_mul_right w (by omega)
    rw [hfib, card_filter_Ico_periodic (pF k) 10080 (pF_periodic k) q (k * w)]
    rfl
  · intro x hx
    have h1 : x ∈ Finset.Ico (210 * w) (420 * w) := (Finset.mem_filter.mp hx).1
    have h2 := Finset.mem_Ico.mp h1
    exact Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hw0).mpr h2.1, (Nat.div_lt_iff_lt_mul hw0).mpr h2.2⟩

/-! ## Assembly: the density of the construction, and all `N` (N6) -/

theorem Xem_Xtop_disjoint (w : ℕ) : Disjoint (Xem w) (Xtop w) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ Finset.Ico (53 * w) (210 * w) := (Finset.mem_filter.mp hx).1
  have h2 := Finset.mem_Ico.mp h1
  have h3 : x ∈ Finset.Ico (210 * w) (420 * w) := hx'
  have h4 := Finset.mem_Ico.mp h3
  omega

/-- `|X_0| = (w/24) * 1868 + 210 w` -/
theorem X0_card {q : ℕ} (hq : 0 < q) :
    (X0 (10080 * q)).card = (10080 * q / 24) * 1868 + 210 * (10080 * q) := by
  have hw0 : 0 < 10080 * q := by omega
  have hd : 24 ∣ 10080 * q := ⟨420 * q, by ring⟩
  unfold X0
  rw [Finset.card_union_of_disjoint (Xem_Xtop_disjoint _), Xem_card hd hw0, sum_Etab]
  have : (Xtop (10080 * q)).card = 210 * (10080 * q) := by
    unfold Xtop
    rw [Nat.card_Ico]
    omega
  rw [this]

theorem rej_subset {w : ℕ} : X0 w \ Aset w ⊆ BadSet w ∪ ExplSet w := by
  classical
  intro x hx
  obtain ⟨hxX, hxA⟩ := Finset.mem_sdiff.mp hx
  by_cases hE : Explained w x
  · apply Finset.mem_union_right
    unfold ExplSet
    refine Finset.mem_filter.mpr ⟨?_, hE⟩
    have h1 := hE.1
    have h2 := X0_lt hxX
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · apply Finset.mem_union_left
    unfold BadSet
    exact Finset.mem_filter.mpr ⟨hxX, hxA, hE⟩

/-- **The counting theorem.**  For `w = 10080 q`, the construction has `|A| ≥ 2324616 q - 111847680`
elements, and `2324616 q = (13837 / 25200) * (420 w)`. -/
theorem main_count {q : ℕ} (hq : 0 < q) : 2324616 * q ≤ (Aset (10080 * q)).card + 111847680 := by
  have hw0 : 0 < 10080 * q := by omega
  have h1 : (X0 (10080 * q) \ Aset (10080 * q)).card + (Aset (10080 * q)).card = (X0 (10080 * q)).card :=
    Finset.card_sdiff_add_card_eq_card (Aset_csf _).1
  have h2 : (X0 (10080 * q) \ Aset (10080 * q)).card ≤ (BadSet (10080 * q)).card + (ExplSet (10080 * q)).card :=
    le_trans (Finset.card_le_card rej_subset) (Finset.card_union_le _ _)
  have h3 := N5 hw0
  have h4 := ExplSet_card hq
  have h5 : ∑ k ∈ Finset.Ico 210 420, Fcnt k = 576744 := by
    rw [Finset.sum_congr rfl (fun k _ => Fcnt_eq k)]
    exact sum_FcntB
  rw [h5] at h4
  have h6 := X0_card hq
  omega

theorem Aset_subset_Icc {w N : ℕ} (hN : 420 * w ≤ N) : Aset w ⊆ Finset.Icc 1 N := by
  intro x hx
  have hX := (Aset_csf w).1 hx
  have h1 := X0_lo hX
  have h2 := X0_lt hX
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem csf_empty : ConsecutiveSumFree (∅ : Finset ℕ) := by
  intro m n h
  simp at h

/-- **N6 (all `N`).**  There is a constant `C` such that for every `N` there is a consecutive-sum-free
`A ⊆ [1, N]` with `|A| ≥ (13837/25200) N - C`.  This is the shape of upstream
`erdos_867.variants.coppersmith_phillips_lower_bound`, with the density `13837/25200 > 13/24`. -/
theorem erdos867_density_13837_25200 :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((13837 / 25200 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by
  refine ⟨((2324616 + 111847680 : ℕ) : ℝ), fun N => ?_⟩
  by_cases hN : N < 4233600
  · refine ⟨∅, Finset.empty_subset _, csf_empty, ?_⟩
    have : (N : ℝ) < 4233600 := by exact_mod_cast hN
    simp only [Finset.card_empty, Nat.cast_zero]
    push_cast
    linarith
  · push_neg at hN
    set q := N / 4233600 with hq
    have hq0 : 0 < q := Nat.div_pos hN (by norm_num)
    have hmod : N % 4233600 < 4233600 := Nat.mod_lt _ (by norm_num)
    have hdm : 4233600 * q + N % 4233600 = N := Nat.div_add_mod N 4233600
    refine ⟨Aset (10080 * q), Aset_subset_Icc (by omega), (Aset_csf _).2, ?_⟩
    have hc := main_count hq0
    have key : 13837 * N ≤ 25200 * ((Aset (10080 * q)).card + (2324616 + 111847680)) := by omega
    have key' : (13837 : ℝ) * N ≤ 25200 * (((Aset (10080 * q)).card : ℝ) + (2324616 + 111847680)) := by
      exact_mod_cast key
    push_cast
    linarith

/-- the same, with the Coppersmith-Phillips density `13/24` (this is exactly the shape of upstream
`erdos_867.variants.coppersmith_phillips_lower_bound`, with `ConsecutiveSumFree` the verbatim copy above). -/
theorem coppersmith_phillips_lower_bound' :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((13 / 24 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by
  obtain ⟨C, hC⟩ := erdos867_density_13837_25200
  refine ⟨C, fun N => ?_⟩
  obtain ⟨A, hA, hcsf, hcard⟩ := hC N
  refine ⟨A, hA, hcsf, ?_⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- non-vacuity of `ConsecutiveSumFree`: `{1,2,3}` is not consecutive-sum-free (`1 + 2 = 3`). -/
theorem not_csf_123 : ¬ ConsecutiveSumFree ({1, 2, 3} : Finset ℕ) := by
  intro h
  exact h 1 2 (by decide) (by decide)

/-- Upstream `erdos_867.variants.lower_bound` (`N/2 - O(1)`), as a corollary. -/
theorem lower_bound' :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((N : ℝ) / 2 - C ≤ (A.card : ℝ)) := by
  obtain ⟨C, hC⟩ := erdos867_density_13837_25200
  refine ⟨C, fun N => ?_⟩
  obtain ⟨A, hA, hcsf, hcard⟩ := hC N
  refine ⟨A, hA, hcsf, ?_⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Upstream `erdos_867.variants.freud` (density `19/36`), as a corollary. -/
theorem freud' :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := erdos867_density_13837_25200
  have hd : (0 : ℝ) < 13837 / 25200 - 19 / 36 := by norm_num
  rw [Filter.eventually_atTop]
  refine ⟨⌈C / (13837 / 25200 - 19 / 36)⌉₊, fun N hN => ?_⟩
  obtain ⟨A, hA, hcsf, hcard⟩ := hC N
  refine ⟨A, hA, hcsf, ?_⟩
  have h1 : C / (13837 / 25200 - 19 / 36) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h2 : C ≤ (13837 / 25200 - 19 / 36) * N := by
    have := (div_le_iff₀ hd).mp h1
    linarith
  nlinarith

/-- Upstream `erdos_867` (`answer(False) ↔ ∃ C, ∀ N, ∀ A ⊆ [1,N], CSF A → |A| ≤ N/2 + C`): the bound `N/2 + O(1)`
fails, because the construction has density `13837/25200 > 1/2`. -/
theorem erdos_867_not' : ¬ ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
    (A.card : ℝ) ≤ (N : ℝ) / 2 + C := by
  rintro ⟨C0, h0⟩
  obtain ⟨C, hC⟩ := erdos867_density_13837_25200
  have hd : (0 : ℝ) < 13837 / 25200 - 1 / 2 := by norm_num
  obtain ⟨A, hA, hcsf, hcard⟩ := hC ⌈(C + C0 + 1) / (13837 / 25200 - 1 / 2)⌉₊
  have h1 := h0 _ A hA hcsf
  have h2 : (C + C0 + 1) / (13837 / 25200 - 1 / 2) ≤ (⌈(C + C0 + 1) / (13837 / 25200 - 1 / 2)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have h3 : C + C0 + 1 ≤ (13837 / 25200 - 1 / 2) * (⌈(C + C0 + 1) / (13837 / 25200 - 1 / 2)⌉₊ : ℝ) := by
    have := (div_le_iff₀ hd).mp h2
    linarith
  nlinarith

/-- The shape of upstream `erdos_867` (`answer(False) ↔ ...`, where `answer(False)` is `False`). -/
theorem erdos_867' : False ↔ ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
    (A.card : ℝ) ≤ (N : ℝ) / 2 + C :=
  ⟨fun h => h.elim, fun h => (erdos_867_not' h).elim⟩

end Erdos867Night
