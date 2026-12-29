import Mathlib

/-! # Erdos 867 - the upper bound (2/3 + eps) N (Adenwalla), in Lean

Statement of `Erdos867Upper.erdos_867.variants.adenwalla` copied from the upstream formal-conjectures file
`FormalConjectures/ErdosProblems/867.lean` (commit c83a94d, 2026-10-22, Apache-2.0, Formal Conjectures
Authors; there the theorem is `erdos_867.variants.adenwalla` in namespace `Erdos867` and is proved with
`sorry`; `ConsecutiveSumFree` below is the verbatim upstream definition).  The upstream repository is not a
Lake dependency of this library, so the transfer to the upstream names is by textual identity of the
definition and of the statement.

Argument (Adenwalla, as recorded on the site; reconstructed here):

* `pair_window`: for a consecutive-sum-free `A` and every `x`, `|A ∩ [x, 4x]| ≤ 2x + 1`.  Let
  `T = A ∩ [x, 2x]`.  For each `b ∈ T` that has a larger element of `T`, let `nxt b` be the least such
  element.  Then `A ∩ [b, nxt b] = {b, nxt b}` (anything strictly between would be a smaller larger element
  of `T`), so `b + nxt b ∉ A` by consecutive-sum-freeness; the sums `b + nxt b` are pairwise distinct (strictly
  increasing in `b`) and lie in `(2x, 4x]`.  So `|T| - 1 + |A ∩ (2x, 4x]| ≤ 2x`.
* `rec_bound`: `3 |A ∩ [1, N]| ≤ 2N + 7 (log_4 N + 1)`, by strong induction, peeling `[x, N]` with `x = ⌈N/4⌉`
  (so `N ≤ 4x`) and recursing on `[1, x - 1]`.
* `erdos_867.variants.adenwalla`: the `(2/3 + ε)` statement, using `log_4 N ≤ √N`.

Axioms of the main theorems are checked in the repo by `#print axioms` (see problems/0867/README.md). -/

namespace Erdos867Upper

open Finset Filter

/-- A finite set of naturals $A=\{a_1<\cdots<a_t\}$ is *consecutive-sum-free* if it has no
solutions to $a_i+a_{i+1}+\cdots+a_j\in A$ with $i<j$; equivalently, whenever an interval
$[m,n]$ contains at least two elements of $A$, the sum of the elements of $A$ lying in
$[m,n]$ is not itself an element of $A$.
(Verbatim from upstream formal-conjectures c83a94d, `FormalConjectures/ErdosProblems/867.lean`.) -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-- the least element of `T` above `b` (junk value if there is none) -/
noncomputable def nxt (T : Finset ℕ) (b : ℕ) : ℕ := sInf {c | c ∈ T ∧ b < c}

theorem nxt_spec {T : Finset ℕ} {b : ℕ} (h : ∃ c ∈ T, b < c) :
    nxt T b ∈ T ∧ b < nxt T b ∧ ∀ c ∈ T, b < c → nxt T b ≤ c := by
  have hne : {c | c ∈ T ∧ b < c}.Nonempty := by
    obtain ⟨c, hc, hbc⟩ := h
    exact ⟨c, hc, hbc⟩
  have hm := Nat.sInf_mem hne
  refine ⟨hm.1, hm.2, fun c hc hbc => ?_⟩
  exact Nat.sInf_le ⟨hc, hbc⟩

/-- **Adenwalla's window lemma.**  A consecutive-sum-free `A` has at most `2x + 1` elements in `[x, 4x]`. -/
theorem pair_window {A : Finset ℕ} (hA : ConsecutiveSumFree A) (x : ℕ) :
    (A ∩ Icc x (4 * x)).card ≤ 2 * x + 1 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = A ∩ Icc x (2 * x) := ⟨_, rfl⟩
  have hTmem : ∀ b, b ∈ T ↔ b ∈ A ∧ x ≤ b ∧ b ≤ 2 * x := by
    intro b
    rw [hT, mem_inter, mem_Icc]
  obtain ⟨T', hT'⟩ : ∃ T' : Finset ℕ, T' = T.filter (fun b => ∃ c ∈ T, b < c) := ⟨_, rfl⟩
  -- (1) at most one element of `T` has no larger element of `T`
  have h1 : T.card ≤ T'.card + 1 := by
    have hsub : T ⊆ T' ∪ (T.filter (fun b => ¬ ∃ c ∈ T, b < c)) := by
      intro b hb
      by_cases h : ∃ c ∈ T, b < c
      · exact mem_union_left _ (by rw [hT']; exact mem_filter.2 ⟨hb, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hb, h⟩)
    have h2 : (T.filter (fun b => ¬ ∃ c ∈ T, b < c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [mem_filter] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ⟨b, hb.1, h⟩ ha.2
      · exact h
      · exact absurd ⟨a, ha.1, h⟩ hb.2
    calc T.card ≤ (T' ∪ (T.filter (fun b => ¬ ∃ c ∈ T, b < c))).card := card_le_card hsub
      _ ≤ T'.card + (T.filter (fun b => ¬ ∃ c ∈ T, b < c)).card := card_union_le _ _
      _ ≤ T'.card + 1 := by omega
  -- (2) the map `b ↦ b + nxt b` injects `T'` into `(2x, 4x] \ A`
  have hT'mem : ∀ b, b ∈ T' → b ∈ T ∧ ∃ c ∈ T, b < c := by
    intro b hb
    rw [hT', mem_filter] at hb
    exact hb
  have h2 : T'.card ≤ ((Ioc (2 * x) (4 * x)) \ A).card := by
    apply Finset.card_le_card_of_injOn (fun b => b + nxt T b)
    · intro b hb
      have hb' : b ∈ T' := by simpa using hb
      obtain ⟨hbT, hex⟩ := hT'mem b hb'
      obtain ⟨hnT, hlt, hmin⟩ := nxt_spec hex
      obtain ⟨hbA, hbx1, hbx2⟩ := (hTmem b).1 hbT
      obtain ⟨hnA, hnx1, hnx2⟩ := (hTmem _).1 hnT
      have hset : Icc b (nxt T b) ∩ A = {b, nxt T b} := by
        ext a
        simp only [mem_inter, mem_Icc, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_contra hne
          push_neg at hne
          have hlt1 : b < a := lt_of_le_of_ne h1 (Ne.symm hne.1)
          have hlt2 : a < nxt T b := lt_of_le_of_ne h2 hne.2
          have haT : a ∈ T := (hTmem a).2 ⟨h3, by omega, by omega⟩
          have := hmin a haT hlt1
          omega
        · rintro (rfl | rfl)
          · exact ⟨⟨le_refl _, hlt.le⟩, hbA⟩
          · exact ⟨⟨hlt.le, le_refl _⟩, hnA⟩
      have hnot : b + nxt T b ∉ A := by
        have hcard : 2 ≤ (Icc b (nxt T b) ∩ A).card := by
          rw [hset, card_pair (ne_of_lt hlt)]
        have := hA b (nxt T b) hcard
        rwa [hset, sum_pair (ne_of_lt hlt)] at this
      have : b + nxt T b ∈ (Ioc (2 * x) (4 * x)) \ A := by
        rw [Finset.mem_sdiff, mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hnot⟩
      simpa using this
    · intro b hb b' hb' heq
      have hb1 : b ∈ T' := by simpa using hb
      have hb2 : b' ∈ T' := by simpa using hb'
      obtain ⟨hbT, hex⟩ := hT'mem b hb1
      obtain ⟨hbT', hex'⟩ := hT'mem b' hb2
      obtain ⟨hnT, hlt, hmin⟩ := nxt_spec hex
      obtain ⟨hnT', hlt', hmin'⟩ := nxt_spec hex'
      simp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmin b' hbT' h
        omega
      · have := hmin' b hbT h
        omega
  -- (3) count
  have h3 : ((Ioc (2 * x) (4 * x)) \ A).card + ((Ioc (2 * x) (4 * x)) ∩ A).card = 2 * x := by
    rw [Finset.card_sdiff_add_card_inter, Nat.card_Ioc]
    omega
  have hsub : A ∩ Icc x (4 * x) ⊆ T ∪ (A ∩ Ioc (2 * x) (4 * x)) := by
    intro a ha
    rw [mem_inter, mem_Icc] at ha
    rw [mem_union]
    by_cases h : a ≤ 2 * x
    · left; exact (hTmem a).2 ⟨ha.1, ha.2.1, h⟩
    · right; rw [mem_inter, mem_Ioc]; exact ⟨ha.1, by omega, ha.2.2⟩
  have h4 : (A ∩ Icc x (4 * x)).card ≤ T.card + (A ∩ Ioc (2 * x) (4 * x)).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  rw [inter_comm A (Ioc (2 * x) (4 * x))] at h4
  omega

/-- the recursion: peel `[x, N]` with `x = ⌈N/4⌉` and recurse on `[1, x - 1]`. -/
theorem rec_bound {A : Finset ℕ} (hA : ConsecutiveSumFree A) (N : ℕ) :
    3 * (A ∩ Icc 1 N).card ≤ 2 * N + 7 * (Nat.log 4 N + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    obtain ⟨x, hx⟩ : ∃ x, x = (N + 3) / 4 := ⟨_, rfl⟩
    have hx1 : 1 ≤ x := by omega
    have hx2 : N ≤ 4 * x := by omega
    have hx3 : 4 * x ≤ N + 3 := by omega
    have hsplit : A ∩ Icc 1 N ⊆ (A ∩ Icc 1 (x - 1)) ∪ (A ∩ Icc x (4 * x)) := by
      intro a ha
      simp only [mem_inter, mem_Icc, mem_union] at ha ⊢
      by_cases h : a < x
      · left; exact ⟨ha.1, ha.2.1, by omega⟩
      · right; exact ⟨ha.1, by omega, by omega⟩
    have hw := pair_window hA x
    have hcard : (A ∩ Icc 1 N).card ≤ (A ∩ Icc 1 (x - 1)).card + (A ∩ Icc x (4 * x)).card :=
      (card_le_card hsplit).trans (card_union_le _ _)
    by_cases hx' : x = 1
    · subst hx'
      have : (A ∩ Icc 1 (1 - 1)) = ∅ := by simp
      rw [this, card_empty] at hcard
      omega
    · have hx4 : 2 ≤ x := by omega
      have hN4 : 5 ≤ N := by omega
      have ih' := ih (x - 1) (by omega)
      have hdiv : x - 1 ≤ N / 4 := by omega
      have hlog1 : Nat.log 4 (x - 1) ≤ Nat.log 4 (N / 4) := Nat.log_mono_right hdiv
      have hlog2 : Nat.log 4 (N / 4) = Nat.log 4 N - 1 := Nat.log_div_base 4 N
      have hlog3 : 1 ≤ Nat.log 4 N := by
        exact Nat.log_pos (by norm_num) (by omega)
      omega

theorem log_sq_le (N : ℕ) : Nat.log 4 N * Nat.log 4 N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
  have h2 : Nat.log 4 N < 2 ^ Nat.log 4 N := Nat.lt_two_pow_self
  have h3 : Nat.log 4 N * Nat.log 4 N ≤ 2 ^ Nat.log 4 N * 2 ^ Nat.log 4 N :=
    Nat.mul_le_mul h2.le h2.le
  have h4 : (2 : ℕ) ^ Nat.log 4 N * 2 ^ Nat.log 4 N = 4 ^ Nat.log 4 N := by
    rw [← mul_pow]; norm_num
  omega

/-- Explicit form: `3 |A| ≤ 2 N + 7 (log_4 N + 1)` for consecutive-sum-free `A ⊆ [1, N]`. -/
theorem adenwalla_explicit {A : Finset ℕ} (hA : ConsecutiveSumFree A) {N : ℕ}
    (hAN : A ⊆ Icc 1 N) : 3 * A.card ≤ 2 * N + 7 * (Nat.log 4 N + 1) := by
  have := rec_bound hA N
  rwa [inter_eq_left.2 hAN] at this

/--
Adenwalla has observed that
$$\lvert A\rvert \leq (\tfrac{2}{3}+o(1))N.$$
(Statement verbatim from upstream formal-conjectures c83a94d.) -/
theorem erdos_867.variants.adenwalla (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (2 / 3 + ε) * (N : ℝ) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 14 / (3 * ε) ≤ M := ⟨⌈14 / (3 * ε)⌉₊, Nat.le_ceil _⟩
  have hM3 : 14 ≤ 3 * ε * M := by
    have h := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 * ε)
    rwa [mul_div_cancel₀ _ (by positivity : (3 * ε) ≠ 0)] at h
  have hM1 : 1 ≤ M := by
    by_contra h
    have : M = 0 := by omega
    rw [this] at hM3
    simp at hM3
    linarith
  filter_upwards [eventually_ge_atTop (M * M + 1)] with N hN A hAN hCSF
  have hexp := adenwalla_explicit hCSF hAN
  set k := Nat.log 4 N with hk
  have hkk : k * k ≤ N := log_sq_le N
  have hkM : k * M ≤ N := by
    rcases le_total k M with h | h
    · exact (Nat.mul_le_mul_right M h).trans (by omega)
    · exact (Nat.mul_le_mul_left k h).trans hkk
  have hMN : M ≤ N := by nlinarith
  have hkMr : (k : ℝ) * M ≤ N := by exact_mod_cast hkM
  have hMNr : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hexpr : 3 * (A.card : ℝ) ≤ 2 * N + 7 * (k + 1) := by exact_mod_cast hexp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- 14 k ≤ 3 ε N  and  14 ≤ 3 ε N
  have e1 : 14 * (k : ℝ) ≤ 3 * ε * N := by
    calc 14 * (k : ℝ) ≤ (3 * ε * M) * k := by nlinarith
      _ = 3 * ε * (k * M) := by ring
      _ ≤ 3 * ε * N := by nlinarith
  have e2 : (14 : ℝ) ≤ 3 * ε * N := by
    calc (14 : ℝ) ≤ 3 * ε * M := hM3
      _ ≤ 3 * ε * N := by nlinarith
  nlinarith

end Erdos867Upper
