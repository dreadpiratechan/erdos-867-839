import Erdos867839v4

/-! # Upstream Statement Pin (`google-deepmind/formal-conjectures` `eaef1164e46409d504791834b49da8428f8b0db0`) -/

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

/-! ## Direct Upstream-Typed Headline v4 Theorems -/
theorem upstream_erdos867_v4_tight_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (100043 / 181440 : ℝ) * (N : ℝ) - 180 ≤ (A.card : ℝ) :=
  Erdos867TrV4.erdos867_v4_tight_all

theorem upstream_erdos867_v4_beats_v3 :
    (166729 / 302400 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  Erdos867TrV4.erdos867_v4_beats_v3

theorem upstream_erdos867_v4_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (100043 / 181440 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (100043 / 181440 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  Erdos867TrV4.erdos867_v4_beats_lores

theorem upstream_erdos839_v4_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (100043 / 181440 : ℝ) ≤ Upstream.upperDensity (Set.range a) :=
  Erdos839TrV4.erdos839_v4_upper_density

theorem upstream_erdos867_trv3_c160_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (166729 / 302400 : ℝ) * (N : ℝ) - 160 ≤ (A.card : ℝ) :=
  Erdos867TrV3V4.erdos867_trv3_c160_all

theorem upstream_erdos867_trv3_exceeds_11_20_from_115000 :
    ∀ N : ℕ, 115000 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) :=
  Erdos867TrV3V4Cover.erdos867_trv3_exceeds_11_20_from_115000

theorem upstream_erdos867_sp29_tight_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (3596333 / 6531840 : ℝ) * (N : ℝ) - 162 ≤ (A.card : ℝ) :=
  Erdos867Sp29.erdos867_sp29_tight_all

theorem upstream_erdos867_c15d_c110_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (166379 / 302400 : ℝ) * (N : ℝ) - 110 ≤ (A.card : ℝ) :=
  Erdos867C15dV4.erdos867_c15d_c110_all

#print axioms upstream_erdos867_v4_tight_all
#print axioms upstream_erdos867_v4_beats_v3
#print axioms upstream_erdos867_v4_beats_lores
#print axioms upstream_erdos839_v4_upper_density
#print axioms upstream_erdos867_trv3_c160_all
#print axioms upstream_erdos867_trv3_exceeds_11_20_from_115000
#print axioms upstream_erdos867_sp29_tight_all
#print axioms upstream_erdos867_c15d_c110_all
