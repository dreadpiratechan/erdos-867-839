# Erdős Problems #867 and #839 — `v6.0.0` (Global Logarithmic Upper Bounds, #839 Theorems & `f(1..200)`)

> **Release status:** Published technical report (`v6.0.0`, `QL-0048`). **Not peer reviewed.** All prior published releases (`v1.0.0`, `v2.0.2`, `v3.0.0`, `v4.0.0`, `v5.0.0`) are preserved on GitHub.

**Author:** Chandler Snively, Quana Labs (`lab@quanalabs.com`)

## Verification-Tiered Headline Results (`Lean 4.27.0` + `lean4checker`: `58/58 PASS`)

### Unrestricted (`L6`) Upper Logarithmic Density Bounds ($\overline{\delta}_{\log}(A)$)

| Certificate / Theorem | Exact / Ceiling Bound | Decimal | Tier / Verification |
| --- | --- | ---: | --- |
| `Erdos839LogUB92_141` | `92/141` | `0.65248227` | **Tier 1 Lean** (63 pure-`Prop` lemmas) |
| `Erdos839LogUB64_99` | `64/99` | `0.64646465` | **Tier 1 Lean** (43 pure-`Prop` lemmas) |
| **`Erdos839LogUB179_279`** | **`179/279`** | **`0.64157706`** | **Tier 1 Lean** (5-core pure-`Prop` DRAT→Lean) |
| `l6_log_k_hit_verified.json` | **`3334/5201`** (clean `300038/468057`) | **`0.64103057`** | **Tier 2** (11/11 pure-Python RUP/DRAT, 35,770 lemmas) |
| `lean_spec_pq_tier3_best.json` | `1274401/2000000` | `0.63720040` | Tier 3 (CP-SAT + Z3 + pure `Fraction`) |
| `lean_spec_pq_r6_best.json` | `6334191/10000000` | `0.63341905` | Tier 3 (12/12 CP-SAT + Z3 + pure `Fraction`) |
| `r7_S7_plus_j6_polish2.json` (`nnz=1`) | **`49253/77910`** (`≤ 3160891/5000000`) | **`0.63217815`** | Tier 3 (exact `Fraction`: `β=5622/12985`, `λ=2/12985`, `min c₂=0`) |
| **`lean_spec_pq_r7_best.json`** (`nnz=5`) | **`6315321/10000000`** | **`0.6315321`** | **Tier 3** (5/5 CP-SAT + Z3 + pure `Fraction`, `2,100/2,100` CSF) |

### Additional Verified Results in `v6.0.0`

- **All-`N` natural pair caps & `L5`/`L4` upper bounds:** **Tier 1 Lean** `120(|A(N)|+|A(N/2)|) ≤ 119N + 151` (`Erdos839PairCap119_120`), `132(|A(N)|+|A(N/2)|) ≤ 131N + 163`, and `L5` `u₀ = 1/9`: `18|A| ≤ 11N + 234` (`UpperBoundU19`). **Hybrid** `L4` (`u₀=1/8`, `B₁=ALL`, `B₀=ℤ`): `≤ 6455050000018657/11340000000000000 ≈ 0.569228395064 < 0.570` (`exact_dual_r4_b0z_all.json`).
- **Unconditional Erdős #839 theorems (Tier 1 Lean):** `limsup (a_{n+1} - a_n) ≥ 3`, `d̄(A) + ½ d̲(A) ≤ 1`, `d̲(A) ≤ 2/3`, no eventually periodic or Beatty SOCF sequences, Generalized `D`-Interleaved Barrier (`δ_log = 0`), `K=2` reciprocal cascade `≥ (1397/1000) ln ln x`, and `2`-adic twin `≥ (118/100) ln ln x`.
- **Exact `f(1)`–`f(200)` (`computation/data/exact_fN_1_to_200.json`, `fN_1_to_200_seq.txt`):** `200/200` proved (`f(200) = 113`), `200/200` pure-Python CSF verified, step differences in `{0, 1}`, all `74/74` values on `127..200` strictly `> 14/25` (`min = 78/139`), plus `16/16` proved `f_{1/8}, f_{1/6}` cutoffs (`exact_f_u18_u16.json`). Note: lower bounds are Python-verified CSF witnesses; optimality upper bounds rely on the Tier 2 Rust branch-and-bound solver (`exact_fn_v3.rs`), not Lean.
- **Preserved `v5.0.0` constructive record (Tier 1 Lean):** `tr_B5_left_FREE = 100043/181440` (`C = 153`, `∀ N ≥ 42,618` pure Lean), `r8_sp29_b3l_p48 = 599677/1088640` (`C = 154`), `r6e_u16_best = 941/1728` (`C = 67`).
- **Honest limitations:** Constructive `ρ > 14/25 = 0.560` was **not** achieved. Neither Erdős #867 nor the two original open questions of Erdős #839 (`d̲ > 0`? `δ_log > 0`?) is solved. Tier 3 `6315321/10^7` relies on `CP-SAT`/`Z3` PB unsatisfiability (not yet Lean/VeriPB-verified), and Narosky's Dec. 2026 external certificate `0.6165015635` remains stronger on `δ̄_log`.

## Reproducibility

```bash
python3 verification/make_manifest.py --check
python3 verification/source_scan.py
python3 computation/audit_all_v6_certs.py
cd lean
LEAN_NUM_THREADS=1 lake build Erdos867839v4 Erdos867839v5 Erdos867839v6
LEAN_NUM_THREADS=1 lake env lean ../verification/AxiomAudit.lean
LEAN_NUM_THREADS=1 lake env lean ../verification/UpstreamPin.lean
```

## Licensing
Code and Lean proofs: Apache-2.0 (`LICENSE`). Manuscript, figures, and data: CC BY 4.0 (`LICENSE-CC-BY-4.0.md`). Upstream `formal-conjectures` snapshots (`verification/upstream/`): Apache-2.0.
