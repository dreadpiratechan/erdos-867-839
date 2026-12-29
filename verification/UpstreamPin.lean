import Erdos867839v2

/-!
# Upstream Statement Pin (`google-deepmind/formal-conjectures` `eaef1164e46409d504791834b49da8428f8b0db0`)

Copies verbatim the definitions from:
- `FormalConjectures/ErdosProblems/867.lean` (`Erdos867.ConsecutiveSumFree`)
- `FormalConjectures/ErdosProblems/839.lean` (`Erdos839.SumOfConsecutiveFree`)
- `FormalConjecturesForMathlib/Data/Set/Density.lean` (`partialDensity`, `upperDensity`)

Proves `rfl` definitional equality against `Erdos867V2.*` / `Erdos839V2.*` and re-states all
three headline theorems directly in terms of the upstream definitions.
Run from `lean-v2/`:  lake env lean verification/UpstreamPin.lean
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

theorem upstream_erdos867_tight_118_all :
    ∀ N : ℕ,
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 118 ≤ (A.card : ℝ) :=
  Erdos867C15dTight.erdos867_tight_118_all

theorem upstream_erdos867_tight_118 :
    ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (166379 / 302400 : ℝ) * (N : ℝ) - 118 ≤ (A.card : ℝ) :=
  Erdos867C15dTight.erdos867_tight_118

theorem upstream_erdos867_exceeds_11_20_from_604801 :
    ∀ N : ℕ, 604801 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) :=
  Erdos867C15dTight.erdos867_exceeds_11_20_from_604801

theorem upstream_erdos839_upper_density_166379_302400 :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (166379 / 302400 : ℝ) ≤ Upstream.upperDensity (Set.range a) :=
  Erdos839C15dTight.erdos839_upper_density_166379_302400

#print axioms upstream_erdos867_tight_118_all
#print axioms upstream_erdos867_tight_118
#print axioms upstream_erdos867_exceeds_11_20_from_604801
#print axioms upstream_erdos839_upper_density_166379_302400
