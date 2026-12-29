import Erdos867839v6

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

/-! ## Direct Upstream-Typed Headline Campaign VI Theorems -/
theorem upstream_erdos839_limsup_gap_ge_3 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    ∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧ 3 ≤ a (n + 1) - a n :=
  Erdos839Campaign6.erdos839_limsup_gap_ge_3 a hpos hmono hsocf

theorem upstream_erdos839_density_cap (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    Upstream.upperDensity (Set.range a) +
        (1 / 2 : ℝ) * Filter.liminf (fun b => Upstream.partialDensity (Set.range a) Set.univ b) Filter.atTop ≤ 1 :=
  Erdos839Campaign6.erdos839_density_cap a hpos hmono hsocf

theorem upstream_erdos839_lowerDensity_le_two_thirds (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    Filter.liminf (fun b => Upstream.partialDensity (Set.range a) Set.univ b) Filter.atTop ≤ 2 / 3 :=
  Erdos839Campaign6.erdos839_lowerDensity_le_two_thirds a hpos hmono hsocf

theorem upstream_erdos839_no_eventually_periodic (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    ¬∃ M Q, 0 < Q ∧ ∀ x : ℕ, M ≤ x → (x ∈ Set.range a ↔ x + Q ∈ Set.range a) :=
  Erdos839Campaign6.erdos839_no_eventually_periodic a hpos hmono hsocf

theorem upstream_erdos839_no_beatty (α β : ℝ)
    (hα : 1 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ¬Upstream.SumOfConsecutiveFree (fun n => ⌊α * ((n : ℝ) + 1) + β⌋₊) :=
  Erdos839Campaign6.erdos839_no_beatty α β hα hβ0 hβ1

theorem upstream_upper_bound_u19 :
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc (N / 9 + 1) N, Upstream.ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (11 / 18 : ℝ) * (N : ℝ) + 13 :=
  UpperBoundU19.upper_bound_u19

theorem upstream_erdos839_log_density_le_92_141 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    Filter.limsup (fun N => (∑ n ∈ Finset.range N with a n ≤ N, (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop ≤ 92 / 141 :=
  Erdos839LogUB92_141.erdos839_upper_log_density_le_92_141 a hpos hmono hsocf

theorem upstream_erdos839_log_density_le_64_99 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    Filter.limsup (fun N => (∑ n ∈ Finset.range N with a n ≤ N, (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop ≤ 64 / 99 :=
  Erdos839LogUB64_99.erdos839_upper_log_density_le_64_99 a hpos hmono hsocf

theorem upstream_erdos839_log_density_le_179_279 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) :
    Filter.limsup (fun N => (∑ n ∈ Finset.range N with a n ≤ N, (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop ≤ 179 / 279 :=
  Erdos839LogUB179_279.erdos839_upper_log_density_le_179_279 a hpos hmono hsocf

open Classical in
theorem upstream_erdos839_pair_sum_cap_131_132 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) (N : ℕ) :
    132 * ({y ∈ Finset.Icc 1 N | y ∈ Set.range a}.card +
        {y ∈ Finset.Icc 1 (N / 2) | y ∈ Set.range a}.card) ≤ 131 * N + 163 :=
  Erdos839LogUB64_99.erdos839_pair_sum_cap_131_132 a hpos hmono hsocf N

open Classical in
theorem upstream_erdos839_pair_sum_cap_119_120 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Upstream.SumOfConsecutiveFree a) (N : ℕ) :
    120 * ({y ∈ Finset.Icc 1 N | y ∈ Set.range a}.card +
        {y ∈ Finset.Icc 1 (N / 2) | y ∈ Set.range a}.card) ≤ 119 * N + 151 :=
  Erdos839PairCap119_120.erdos839_pair_sum_cap_119_120 a hpos hmono hsocf N

theorem upstream_erdos839_div_recip_k2 :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
        (1397 / 1000 : ℝ) * Real.log (Real.log (x : ℝ)) ≤
          ∑ n ∈ Finset.range x with a n ≤ x, (1 : ℝ) / (a n : ℝ) :=
  ⟨Erdos839DivRecipK2.k2Seq, Erdos839DivRecipK2.k2Seq_pos, Erdos839DivRecipK2.k2Seq_strictMono,
   Erdos839DivRecipK2.k2Seq_socf, Erdos839DivRecipK2.k2Seq_recip_ge_1397_log_log⟩

theorem upstream_erdos839_div_recip_2adic :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ Upstream.SumOfConsecutiveFree a ∧
      ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
        (118 / 100 : ℝ) * Real.log (Real.log (x : ℝ)) ≤
          ∑ n ∈ Finset.range x with a n ≤ x, (1 : ℝ) / (a n : ℝ) :=
  ⟨Erdos839DivRecip2Adic.a2Seq, Erdos839DivRecip2Adic.a2Seq_pos, Erdos839DivRecip2Adic.a2Seq_strictMono,
   Erdos839DivRecip2Adic.a2Seq_socf, Erdos839DivRecip2Adic.a2Seq_recip_ge_118_log_log⟩

theorem upstream_erdos839_d_interleaved_barrier (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (B : ℕ → Finset ℕ) (M : ℕ → ℝ) (D : ℕ) (hD : 1 ≤ D)
    (c0 lam c : ℝ) (hc0 : 0 < c0) (hc0_lt : c0 < 1) (hlam : 1 < lam) (hc : 0 < c)
    (hM_pos : ∀ k, 0 < M k)
    (hne : ∀ k, (B k).Nonempty)
    (hbd : ∀ k, ∀ x ∈ B k, c0 * M k ≤ (x : ℝ) ∧ (x : ℝ) ≤ M k)
    (hgrow : ∀ k, lam * M k ≤ M (k + 1))
    (hiso : ∀ k, ∀ x ∈ B (k + D), c * (∑ y ∈ B k, (y : ℝ)) ≤ (x : ℝ))
    (hcov : ∀ n, ∃ k, a n ∈ B k) :
    Filter.Tendsto (fun x : ℕ =>
      (∑ n ∈ Finset.range x with a n ≤ x, (1 : ℝ) / (a n : ℝ)) / Real.log (x : ℝ))
      Filter.atTop (nhds 0) :=
  Erdos839DInterleavedBarrier.d_interleaved_logDensity_zero a hpos hmono B M D hD c0 lam c hc0 hc0_lt hlam hc hM_pos hne hbd hgrow hiso hcov

#print axioms upstream_erdos839_limsup_gap_ge_3
#print axioms upstream_erdos839_density_cap
#print axioms upstream_erdos839_lowerDensity_le_two_thirds
#print axioms upstream_erdos839_no_eventually_periodic
#print axioms upstream_erdos839_no_beatty
#print axioms upstream_upper_bound_u19
#print axioms upstream_erdos839_log_density_le_92_141
#print axioms upstream_erdos839_log_density_le_64_99
#print axioms upstream_erdos839_log_density_le_179_279
#print axioms upstream_erdos839_pair_sum_cap_131_132
#print axioms upstream_erdos839_pair_sum_cap_119_120
#print axioms upstream_erdos839_div_recip_k2
#print axioms upstream_erdos839_div_recip_2adic
#print axioms upstream_erdos839_d_interleaved_barrier
