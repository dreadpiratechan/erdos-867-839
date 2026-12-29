import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.CompleteField
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card

/-!
# Verbatim Upstream Definitions for Erdős Problems #867 and #839

Copied verbatim from `google-deepmind/formal-conjectures` commit
`eaef1164e46409d504791834b49da8428f8b0db0` so that every theorem in `erdos867839v2`
is definitionally equal (`rfl`) to the upstream problem statements.
-/

open Filter Set

namespace Erdos867V2

def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

end Erdos867V2

namespace Erdos839V2

def SumOfConsecutiveFree (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ j k : ℕ, j ≤ k → k < i →
    a i ≠ ∑ l ∈ Finset.Icc j k, a l

noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ partialDensity S A b

end Erdos839V2
