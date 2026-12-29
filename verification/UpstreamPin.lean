import Erdos867839v5

/-! # Upstream Statement Pin (`google-deepmind/formal-conjectures` `eaef1164e46409d504791834b49da8428f8b0db0`)
    Campaign V (`lean-v5/`): exact `rfl` definitional pins + upstream-typed theorems & `#print axioms`. -/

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

/-! ## Direct Upstream-Typed Headline Campaign V Theorems -/
theorem upstream_trv4_c153_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (100043 / 181440 : ℝ) * (N : ℝ) - 153 ≤ (A.card : ℝ) :=
  Erdos867TrV4V5Paired.erdos867_trv4_c153_all

theorem upstream_trv4_cover_42618 :
    ∀ N : ℕ, 42618 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) :=
  Erdos867TrV4Cover42k.erdos867_exceeds_11_20_from_42618

theorem upstream_trv3v4_cover_85000 :
    ∀ N : ℕ, 85000 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) :=
  Erdos867TrV3V4Cover85k.erdos867_trv3_exceeds_11_20_from_85000

theorem upstream_trv3_c144_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (166729 / 302400 : ℝ) * (N : ℝ) - 144 ≤ (A.card : ℝ) :=
  Erdos867TrV3V5Paired.erdos867_trv3_c144_all

theorem upstream_c15d_c103_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (166379 / 302400 : ℝ) * (N : ℝ) - 103 ≤ (A.card : ℝ) :=
  Erdos867C15dV5Paired.erdos867_c15d_c103_all

theorem upstream_sp29_c158_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (3596333 / 6531840 : ℝ) * (N : ℝ) - 158 ≤ (A.card : ℝ) :=
  Erdos867Sp29V5Paired.erdos867_sp29_c158_all

theorem upstream_sp29r8_c154_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (599677 / 1088640 : ℝ) * (N : ℝ) - 154 ≤ (A.card : ℝ) :=
  Erdos867Sp29R8V5Paired.erdos867_sp29r8_c154_all

theorem upstream_sp29r8_beats_lores :
    (1380992183 / 2508226560 : ℝ) < (599677 / 1088640 : ℝ) ∧
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
        (599677 / 1088640 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ) :=
  Erdos867Sp29R8.erdos867_sp29r8_beats_lores

theorem upstream_erdos839_sp29r8_upper_density :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (599677 / 1088640 : ℝ) ≤ Upstream.upperDensity (Set.range a) :=
  Erdos839Sp29R8.erdos839_sp29r8_upper_density

theorem upstream_r6e_u16_c67_all :
    ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, Upstream.ConsecutiveSumFree A ∧
      (941 / 1728 : ℝ) * (N : ℝ) - 67 ≤ (A.card : ℝ) :=
  Erdos867R6eU16V5Paired.erdos867_r6e_c67_all

theorem upstream_upper_u12 :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (N / 12 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (5 / 8 : ℝ) * (N : ℝ) + 10 :=
  fun _ _ hsub hcsf => Erdos867UpperBoundU12.erdos867_u12_le_5_8 hsub hcsf

theorem upstream_upper_u16_compact :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (6 * N / 36 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (167 : ℝ) / (288 : ℝ) * (N : ℝ) + (22 : ℝ) :=
  Erdos867UpperU16.upper_bound

theorem upstream_upper_u16_tight :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (8 * N / 48 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (1037 : ℝ) / (1800 : ℝ) * (N : ℝ) + (70 : ℝ) :=
  Erdos867UpperU16Tight.upper_bound

theorem upstream_upper_u15 :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (8 * N / 40 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (263 : ℝ) / (480 : ℝ) * (N : ℝ) + (39 : ℝ) :=
  Erdos867UpperU15.upper_bound

theorem upstream_upper_u15_tight :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (24 * N / 120 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (197 : ℝ) / (360 : ℝ) * (N : ℝ) + (119 : ℝ) :=
  Erdos867UpperU15Tight.upper_bound

theorem upstream_upper_u18_compact :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (6 * N / 48 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (1403 : ℝ) / (2304 : ℝ) * (N : ℝ) + (86 : ℝ) :=
  Erdos867UpperU18.upper_bound

theorem upstream_upper_u18_tight :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (12 * N / 96 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (1927 : ℝ) / (3168 : ℝ) * (N : ℝ) + (168 : ℝ) :=
  Erdos867UpperU18Tight.upper_bound

theorem upstream_erdos839_div_recip :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      (1 / 2 : ℝ) ≤ Upstream.upperDensity (Set.range a) ∧
      Filter.atTop.liminf (fun b : ℕ => Upstream.partialDensity (Set.range a) Set.univ b) = 0 ∧
      (∀ C : ℝ, ∃ N : ℕ, C < ∑ n ∈ Finset.range N, (1 : ℝ) / (a n : ℝ)) :=
  ⟨Erdos839DivRecip.aSeq, Erdos839DivRecip.aSeq_pos, Erdos839DivRecip.aSeq_strictMono,
   Erdos839DivRecip.aSeq_socf, Erdos839DivRecip.aSeq_upperDensity_ge_half_limsup,
   Erdos839DivRecip.aSeq_lowerDensity_eq_zero_liminf, Erdos839DivRecip.aSeq_recip_diverges⟩

#print axioms upstream_trv4_c153_all
#print axioms upstream_trv4_cover_42618
#print axioms upstream_trv3v4_cover_85000
#print axioms upstream_trv3_c144_all
#print axioms upstream_c15d_c103_all
#print axioms upstream_sp29_c158_all
#print axioms upstream_sp29r8_c154_all
#print axioms upstream_sp29r8_beats_lores
#print axioms upstream_erdos839_sp29r8_upper_density
#print axioms upstream_r6e_u16_c67_all
#print axioms upstream_upper_u12
#print axioms upstream_upper_u16_compact
#print axioms upstream_upper_u16_tight
#print axioms upstream_upper_u15
#print axioms upstream_upper_u15_tight
#print axioms upstream_upper_u18_compact
#print axioms upstream_upper_u18_tight
#print axioms upstream_erdos839_div_recip
