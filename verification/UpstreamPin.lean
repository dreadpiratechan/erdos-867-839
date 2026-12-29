import Erdos867839v3

/-!
# Upstream Statement Pin (`google-deepmind/formal-conjectures` `eaef1164e46409d504791834b49da8428f8b0db0`)

Copies verbatim the definitions from:
- `FormalConjectures/ErdosProblems/867.lean` (`Erdos867.ConsecutiveSumFree`)
- `FormalConjectures/ErdosProblems/839.lean` (`Erdos839.SumOfConsecutiveFree`)
- `FormalConjecturesForMathlib/Data/Set/Density.lean` (`partialDensity`, `upperDensity`)

Proves `rfl` definitional equality against `Erdos867V2.*` / `Erdos839V2.*` and re-states all
headline v3 theorems directly in terms of the upstream definitions.
Run from `lean-v3/`:  lake env lean verification/UpstreamPin.lean
-/

open Filter Set

namespace Upstream

def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

def SumOfConsecutiveFree (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ j k : ℕ, j ≤ k → k < i →
    a i ≠ ∑ l ∈ Finset.Icc j k, a l

noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ partialDensity S A b

end Upstream

/-! ## Exact `rfl` Definitional Equality Pins -/

example : @Upstream.ConsecutiveSumFree = @Erdos867V2.ConsecutiveSumFree := rfl
example : @Upstream.SumOfConsecutiveFree = @Erdos839V2.SumOfConsecutiveFree := rfl
example : @Upstream.partialDensity ℕ = @Erdos839V2.partialDensity ℕ := rfl
example : @Upstream.upperDensity ℕ = @Erdos839V2.upperDensity ℕ := rfl

/-! ## Direct Upstream-Typed Headline Theorems -/

theorem upstream_erdos867_v3_tight_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 169 ≤ (A.card : ℝ) :=
  Erdos867TrV3.erdos867_v3_tight_all

theorem upstream_erdos867_v3_tight :
    ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - 169 ≤ (A.card : ℝ) :=
  Erdos867TrV3.erdos867_v3_tight

theorem upstream_erdos867_v3_exceeds_11_20 :
    ∀ N : ℕ, 124953 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) :=
  Erdos867TrV3.erdos867_v3_exceeds_11_20

theorem upstream_erdos867_v3_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (166729 / 302400 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  Erdos867TrV3.erdos867_v3_beats_lores

theorem upstream_erdos839_v3_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (166729 / 302400 : ℝ) ≤ Upstream.upperDensity (Set.range a) :=
  Erdos839TrV3.erdos839_v3_upper_density

theorem upstream_erdos839_v3_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (166729 / 302400 : ℝ) ∧
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (166729 / 302400 : ℝ) ≤ Upstream.upperDensity (Set.range a) :=
  Erdos839TrV3.erdos839_v3_beats_lores

#print axioms upstream_erdos867_v3_tight_all
#print axioms upstream_erdos867_v3_tight
#print axioms upstream_erdos867_v3_exceeds_11_20
#print axioms upstream_erdos867_v3_beats_lores
#print axioms upstream_erdos839_v3_upper_density
#print axioms upstream_erdos839_v3_beats_lores
