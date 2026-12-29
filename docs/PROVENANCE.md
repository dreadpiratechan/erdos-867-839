# Provenance and Docstring Cross-Reference

## File Provenance

The 12 Lean proof modules under `lean/Erdos/Proofs/` are **byte-identical** copies of the original local formalization completed on **2026-10-23**:

- `P0867.lean` — generic finite greedy lemmas (`N1`, `N2`), verbatim `ConsecutiveSumFree`, and initial `G = 420, Q = 24` (`13837/25200`) theorem.
- `P0867Gen.lean` — table-parametric finite proof (`Params`, `N3`–`N6`, marker-counting `N5`, theorem `density`).
- `P0867Upper.lean` — Lean formalization of Adenwalla's `2/3 + ε` upper bound (`pair_window`, `rec_bound`, `adenwalla_explicit`).
- `P0867Q144dTab.lean`, `P0867Q144dF1.lean`, `P0867Q144dF2.lean`, `P0867Q144dF3.lean`, `P0867Q144d.lean` — generated kernel-checked certificate for `computation/data/construction_G120_Q144_c15d.json` (`166379/302400`).
- `P0839.lean` — verbatim `SumOfConsecutiveFree`, `partialDensity`, `upperDensity`, and initial `G = 420` infinite theorem.
- `P0839Gen.lean` — table-parametric infinite gluing proof (`keep_iff_of_agree`, `bmark`, `levA`, theorem `erdos839_gen`).
- `P0839Upper.lean` — matching `2/3` upper bound for infinite sequences (`upperDensity_le_two_thirds`).
- `P0839Q144d.lean` — generated instantiation of `Erdos839Gen.erdos839_gen` for `c15d` (`166379/302400`).

Keeping these 12 modules byte-identical ensures exact reproducibility with `computation/lean_gen.py` and preserves the original verified source text without post-hoc edits.

## Known Stale Docstring Comments in the Preserved Lean Modules

Because the 12 proof modules were preserved verbatim from an earlier monorepo layout, a few *comment-only* docstrings mention superseded paths, hashes, or intermediate tables. None affect any Lean statement or proof term:

1. **Upstream commit hash:** Comments in `P0867*.lean` and `P0839*.lean` mention `formal-conjectures` commit `c83a94d` (2026-10-22). This release re-pins verbatim against commit **`eaef1164e46409d504791834b49da8428f8b0db0`** (2026-12-28) via `verification/generated/UpstreamPin.lean`, proving `rfl` definitional equality for every definition and deriving the current `erdos_867` statement (`¬ ∃ C : ℝ, ...`, without the older `answer(False)` wrapper).
2. **Header in `P0839Upper.lean`:** Comments refer to the earlier intermediate table `P0839Q72` (`6233/11340`). That intermediate module is omitted from this minimal release; the headline lower bound proved here is `166379/302400` (`Erdos839Q144d.erdos839_upper_density_166379_302400`), so the proved interval is `[166379/302400, 2/3]`.
3. **Old monorepo paths:** Generated headers cite `problems/0867/lean_gen.py`, `problems/0867/README.md`, and `problems/0839/README.md`. In this standalone repository, the corresponding files are `computation/lean_gen.py`, `computation/data/construction_G120_Q144_c15d.json`, and `README.md`.
4. **`45 (C1) triples` in `P0867Q144dTab.lean`:** For `c15d`, both the number of emitter cells (`c ∈ [15, 60)`) and the number of emitter-to-emitter `(c, j, k)` `(C1)` triples with `k ∈ [15, 60)` happen to equal **45** (`C1_chunk0..2` checks all 45 emitter cells across all relevant `(j, k)`).
5. **Dot-notation rewrite in `UpstreamPin.lean`:** `UpstreamDensity.upperDensity` replaces `S.partialDensity A b` (which uses `Set.partialDensity` inside `namespace Set`) with `partialDensity S A b` inside `namespace UpstreamDensity`. `pin_upperDensity` proves definitional equality by `rfl`.

## AI Assistance Disclosure

The search software (`fast8` parallel-tempering annealer), Lean 4 formalizations, Python/Rust verification scripts, structural analysis, literature synthesis, and manuscript drafting were produced with substantial AI assistance (Claude and Codex / Gemini agent workflows) under the direction, review, and release authority of **Chandler Snively (Quana Labs)**. All mathematical theorems in this release are mechanically checked by the Lean 4.27.0 kernel and `lean4checker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. This work has **not** undergone independent human peer review.
