# Erdős Problems #867 and #839 — `v4.0.0` (Beyond Triple Resonance)

> **Release status:** Published technical report (`v4.0.0`, `QL-0048`). **Not peer reviewed.** Prior published releases (`v1.0.0`, `v2.0.2`, `v3.0.0`) are preserved on GitHub.

**Author:** Chandler Snively, Quana Labs (`lab@quanalabs.com`)

## Verification-Tiered Results

| Result | Exact Density $\delta$ | Decimal | Finite $C$ | Threshold ($20f(N) > 11N$) | #839 Upper Density | Verification Tier |
| --- | --- | ---: | ---: | --- | --- | --- |
| **`tr_B5_left_FREE`** | **`100043/181440`** | `0.551383377425` | **`180`** | `130,117` (pure Lean) | `≥ 100043/181440` | Lean 4.27.0 + `lean4checker` (16/16) |
| **`tr_166729_302400`** | `166729/302400` | `0.551352513228` | **`160`** | `115,000` (pure Lean `O(rows)` cover) / `40,200` (Rust multi-cover) | `≥ 166729/302400` (v3) | Lean 4.27.0 + `lean4checker` (16/16) |
| **`sp29_tr_b0_b2l`** (non-`1/5` spine) | `3596333/6531840` | `0.550584980649` | **`162`** | `276,933` (pure Lean) | — | Lean 4.27.0 + `lean4checker` (16/16) |
| **`c15d_min`** | `166379/302400` | `0.550195105820` | **`110`** | `563,797` (pure Lean) | `≥ 166379/302400` (v2) | Lean 4.27.0 + `lean4checker` (16/16) |

## What Campaign IV Establishes (and What It Does **Not**)

1. **New Lean-verified record:** `tr_B5_left_FREE` achieves `100043/181440 ≈ 0.551383377425` (`+1/32400` above `v3.0.0`, `+0.000798` above Lores's reported `1380992183/2508226560`), for both Erdős #867 and #839.
2. **Shared-endpoint floor telescoping (Upgrade A):** slashes certified error constants uniformly across all 4 constructions (`tr_v3`: `169 → 160`, `c15d`: `118 → 110`, `tr_B5_left_FREE`: `180`, `sp29_tr_b0_b2l`: `162`). Analytical Upgrade B further achieves `tr_v3: C = 152` (not yet formalized in Lean).
3. **Pure-Lean `O(rows)` checkpoint cover:** proves `20 f(N) > 11 N` for all `N ≥ 115,000` with zero brute-force sets (`36` checkpoints). Compiled Rust multi-cover (`tr_v3` + `tr_B5_left_FREE`) extends coverage to `N ≥ 40,200`.
4. **Honest negative result on `0.560` (LP relaxation bounds):** Target `δ > 0.560` was **NOT** achieved. A HiGHS floating-point all-periods mod-12 Karp LP relaxation bounds `{B3, B7, B8}` at `u_0 = 1/6` by **`499/900 ≈ 0.554444 < 0.555 < 5/9 < 0.560`** even with `B2, B4, B5, B6` free over all `p ∈ ℕ`. Releasing `B7 = (1/3, 2/5]` gives an LP relaxation upper bound of `407/720 ≈ 0.565278` (necessary condition only — not a constructive bound, as it relaxes pairwise `B2 ↔ B7` dynamic consistency). Neither LP bound is yet formalized as an exact rational Lean dual certificate.

## Reproducibility

```bash
cd lean
LEAN_NUM_THREADS=1 lake build Erdos867839v4
LEAN_NUM_THREADS=1 lake env lean ../verification/AxiomAudit.lean
LEAN_NUM_THREADS=1 lake env lean ../verification/UpstreamPin.lean
python ../verification/source_scan.py
python ../verification/make_manifest.py --check
```

## Licensing
Code and Lean proofs: Apache-2.0 (`LICENSE`). Manuscript, figures, and data: CC BY 4.0 (`LICENSE-CC-BY-4.0.md`). Upstream `formal-conjectures` snapshots (`verification/upstream/`): Apache-2.0.
