# Erdős Problems #867 and #839 — `v5.0.0` (Campaign V Formal Consolidation)

> **Release status:** Published technical report (`v5.0.0`, `QL-0048`). **Not peer reviewed.** Prior published releases (`v1.0.0`, `v2.0.2`, `v3.0.0`, `v4.0.0`) are preserved on GitHub.

**Author:** Chandler Snively, Quana Labs (`lab@quanalabs.com`)

## Verification-Tiered Results (`Lean 4.27.0` + `lean4checker`: `44/44 PASS`)

### Constructive Lower Bounds (`#867` Finite & `#839` Upper Density)

| Construction | Spine | Exact Density $\delta$ | Decimal | Paired Lean $C$ | Threshold / Note | Verification Tier |
| --- | :---: | --- | ---: | ---: | --- | --- |
| **`tr_B5_left_FREE`** *(record)* | `1/5` | **`100043/181440`** | `0.551383377425` | **`153`** *(was `180`)* | **`N ≥ 42,618` pure Lean** | Lean 4.27.0 + `lean4checker` (44/44) |
| **`tr_166729_302400`** | `1/5` | `166729/302400` | `0.551352513228` | **`144`** *(was `160`)* | `N ≥ 85,000` pure Lean | Lean 4.27.0 + `lean4checker` (44/44) |
| **`r8_sp29_b3l_p48`** *(new)* | `29/144` | **`599677/1088640`** | `0.550849684009` | **`154`** *(tight `170`)* | Beats Lores; `#839` `roundLoss ≤ 85` | Lean 4.27.0 + `lean4checker` (44/44) |
| **`sp29_tr_b0_b2l`** | `29/144` | `3596333/6531840` | `0.550584980649` | **`158`** *(was `162`)* | Prior non-`1/5` spine | Lean 4.27.0 + `lean4checker` (44/44) |
| **`c15d_min`** | `1/5` | `166379/302400` | `0.550195105820` | **`103`** *(was `110`)* | Baseline 9-band | Lean 4.27.0 + `lean4checker` (44/44) |
| **`r6e_u16_best`** *(new `u₀=1/6`)* | `1/5` | **`941/1728`** | `0.544560185185` | **`67`** *(tight `79`)* | Beats `rec_16 = 235/432` | Lean 4.27.0 + `lean4checker` (44/44) |

### Level-5 Unrestricted Cutoff Upper Bounds (`A ⊆ {⌊u₀ N⌋ + 1, …, N}`)

| Cutoff $u_0$ | Tightest Lean Bound | Decimal | Comparison | Tier 3 Exact (`M=6, j≤4`) |
| :---: | --- | ---: | --- | --- |
| `1/12` | `5/8 N + 10` (`UpperBoundU12`) | `0.625000` | Elementary 9-line proof | — |
| `1/8` | `1927/3168 N + 168` (`UpperBoundU18Tight`; compact `1403/2304 N + 86`) | `0.608270` | `< 39/64` (`0.609375`) | `≤ 0.6069536130` |
| `1/6` | `1037/1800 N + 70` (`UpperBoundU16Tight`; compact `167/288 N + 22`) | `0.576111` | `< 83/144` (`0.576389`) | `≤ 0.5758099415` |
| `1/5` | `197/360 N + 119` (`UpperBoundU15Tight`; compact `263/480 N + 39`) | `0.547222` | `< 11/20` (`0.550000`) | `493/900` (`den ≤ 10⁴`) |

### Additional Verified Results
- **Level-4 `B₇`-only closure (Tier 3 exact `Fraction`, zero matrix rounding, zero case splits):** `u₀ = 1/6, {B₃, B₈}` fixed, `B₇` free `⇒ δ ≤ 0.556588956239 < 557/1000 < 14/25 = 0.560` (`computation/data/exact_dual_b7free_m6.json`).
- **Eventual `20f(N) > 11N` coverage:** Pure-Lean **`∀ N ≥ 42,618`** (`TrV4Cover42k.lean`, `-72,382` vs `v4.0.0`). Saved `verify_every=1` Rust log + 4 Python-verified CSF gap witnesses (`{33971..33974}`) cover `[31,000..42,618]` gap-free.
- **Erdős #839 divergent reciprocal sum (`Erdos839DivRecip.lean`, Tier 1 Lean):** Explicit `18 | M_k` SOCF sequence $A^*$ with $\overline{d}(A^*) \ge 1/2$ (`limsup`), $\underline{d}(A^*) = 0$ (`liminf`), and $\sum_n 1/a_n = \infty$ (no priority claim over Freud 1993). Tier-2/3 3-layer `162 | M_k` upgrade $A^{**}$ reaches $\overline{d} = 41/81 > 1/2$ and $\sum_{a \le x} 1/a \ge (1.27886 - o(1))\ln\ln x$.
- **Exact finite extremizers `f(1)`–`f(126)` (`exact_fN_ext.json`):** `126/126` lower bounds Python-verified CSF; optimality upper bounds rely on `exact_fn_v2.rs` (self-tested vs exhaustive $2^N$ on $N = 1$–$18$).
- **Honest limitations:** Primary exploratory target $\rho > 14/25 = 0.560$ was **not** achieved constructively. Neither Erdős #867 nor the two original open questions of Erdős #839 ($\underline{d} > 0$? $\delta_{\log} > 0$?) is solved.

## Reproducibility

```bash
cd lean
LEAN_NUM_THREADS=1 lake build Erdos867839v4 Erdos867839v5
LEAN_NUM_THREADS=1 lake env lean ../verification/AxiomAudit.lean
LEAN_NUM_THREADS=1 lake env lean ../verification/UpstreamPin.lean
python3 ../verification/source_scan.py
python3 ../verification/make_manifest.py --check
python3 ../computation/verify_l5_duals.py ../computation/data/exact_dual_round7_lean_targets.json
python3 ../computation/a1_verify_dual_independent.py ../computation/data/exact_dual_b7free_m6.json
```

## Licensing
Code and Lean proofs: Apache-2.0 (`LICENSE`). Manuscript, figures, and data: CC BY 4.0 (`LICENSE-CC-BY-4.0.md`). Upstream `formal-conjectures` snapshots (`verification/upstream/`): Apache-2.0.
