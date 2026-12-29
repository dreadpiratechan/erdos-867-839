# Adversarial Mathematical Referee Report: Erdős #867 and #839 (`166379/302400`)

**Phase 2 Independent Formal Audit** — Conducted 2026-12-28 on the standalone release package (`repo/lean/Erdos/Proofs/`, `repo/verification/generated/UpstreamPin.lean`, `repo/verification/upstream/`, and `repo/docs/NOVELTY_AND_PRIORITY.md`).  
*(Note: This is an internal AI-assisted adversarial review, NOT human peer review.)*

## Overall Verdict: **PASS WITH MINOR FINDINGS**

No soundness bugs, quantifier inversions, indexing errors, off-by-one failures, vacuous hypotheses, cross-block gluing counterexamples, or weakened upstream definition pins were found across the Lean proofs or `UpstreamPin.lean`. Every audited edge case (`N = 0, 1`, `N < 2HP`, `J ∈ {0, 1}`, `c0 = H`, duplicate list entries, `j = k` vs `j < k`, 0-based vs 1-based indexing, `ℕ` truncated subtraction, `x = 0` in `pair_window`, and cross-block sums in `P0839Gen.lean`) holds rigorously.

---

## Severity-Ranked Findings & Resolution Status

### CRITICAL
None found.

### MAJOR
None found.

### MINOR

1. **Stale bound and missing module reference in `P0839Upper.lean` docstring** (`lines 7–8, 21–22`)
   - *Finding:* Header prose cites `P0839Q72` (`6233/11340`), which is not included in the minimal standalone release (the release proves `166379/302400 ≤ s ≤ 2/3` via `P0839Q144d`).
   - *Resolution:* The 12 Lean proof modules are intentionally preserved **byte-identical** to the original 2026-10-23 formalization for provenance and `lean_gen.py` reproducibility. Documented explicitly in `docs/PROVENANCE.md` and Section 7 of the manuscript.

2. **Stale pre-release monorepo paths and old upstream commit hash in Lean docstrings**
   - *Finding:* Header comments in the copied Lean files reference commit `c83a94d`, `answer(False)`, `problems/0867/lean_gen.py`, `problems/0867/README.md`, and `problems/0839/README.md`. The release pins `google-deepmind/formal-conjectures` commit `eaef1164e46409d504791834b49da8428f8b0db0` (where `erdos_867` is `¬ ∃ C : ℝ, ...`).
   - *Resolution:* Documented in `docs/PROVENANCE.md`. `UpstreamPin.lean` itself matches `eaef1164` verbatim and proves `rfl` definitional equalities.

3. **Minor syntactic (non-semantic) dot-notation rewrite in `UpstreamPin.lean`** (`line 48`)
   - *Finding:* Upstream `Density.lean` writes `S.partialDensity A b` inside `namespace Set`; `UpstreamPin.lean` writes `partialDensity S A b` inside `namespace UpstreamDensity`.
   - *Resolution:* Confirmed definitionally identical (`pin_upperDensity` proved by `rfl`). Noted in `docs/PROVENANCE.md`.

4. **Precision and wording edits in `docs/NOVELTY_AND_PRIORITY.md`**
   - *Finding:* Qualify Yi Yu's transfer theorem as applying to uniform finite lower bounds / `liminf`; add `local;` to the #839 release date row; state exact `Erdos867Gen.Params` prerequisites (full top half, `c0 > 0`, `hJ`, `hL`, `hQP`, `hPQ`, `hC1`, and `2 ≤ D` for #839); fix typo `Folkore` → `Folklore`; clarify `P0839Gen.lean` + `P0839Q144d.lean` attribution; distinguish individually opened EPD pages from listing-sourced IDs.
   - *Resolution:* **All applied** in `docs/NOVELTY_AND_PRIORITY.md`.

5. **Comment phrasing `45 (C1) triples` in `P0867Q144dTab.lean`** (`line 7`)
   - *Finding:* Referee flagged that `60 - 15 = 45` emitter cells are checked and questioned whether there are 45 `(c, j, k)` triples.
   - *Resolution:* Independently verified by `computation/verify_independent.py` and `computation/certificate.py` that `c15d` happens to have **both** 45 emitter cells (`c ∈ [15, 60)`) **and** exactly 45 `(c, j, k)` emitter-to-emitter `(C1)` triples (all disjoint: `j = 2` for `c ∈ [15, 29]`, plus `j = 3` for `c ∈ [15, 19]`, with `k ∈ [c0, 60)`). Verified in `docs/PROVENANCE.md`.

6. **Empty `verification/logs/` during intermediate snapshot**
   - *Resolution:* Logs are populated by the clean Lean build pipeline (`build_*.log`, `axiom_audit.log`, `upstream_pin.log`, `lean4checker_Erdos867839.log`), `verify_independent.log`, and `verify_csf_rust.log`.

### NOTES
- **Loose additive constant `C = 3,993,096 + 31,956,480 = 35,949,576` in Lean's `N5`:** Intentionally looser than the older unformalized human Lemma 4' bound; explicitly reconciled in Section 4 of the manuscript.
- **`Params.hE` scope outside `[c0, H)`:** Soundness unaffected; in `P0867Q144dTab.lean`, `Etab c = []` outside `[15, 60)` so `S2` is exact.
- **Lean version note:** Release uses Lean `4.27.0` (matching the pinned `formal-conjectures` commit's Mathlib rev `v4.27.0`); December 2026 competing Lean results use `4.32.0`–`4.35.0`.

---

## Specific Checks Confirmed Sound

- **(a) Quantifiers, endpoints & indexing:** `P0867Gen.density` handles `N = 0, 1` and `N < 2HP` via `A = ∅`; `Erdos839.SumOfConsecutiveFree` is 0-based with `j = k` ruled out by `StrictMono.injective`; `P0839Gen.partialDensity_aseq` and `P0839Upper.partialDensity_eq` align `Iio b` with `initSeg a (b - 1)`; `ℕ` truncated subtraction is safe throughout.
- **(b) `P0867Gen.lean`:** `C1PropB → C1Prop`, `TsetB_eq`, `pure_of_noDefect`, `win_facts`, `card_le_markers_gen`, `winOf_unique`, `rej_level`, `N5`, `ExplSet_card`, `FcntB_eq_M`, `cntIcoM_add`, `FcntB_block`, `main_count`, `density` all confirmed sound. Block partition in `P0867Q144d.sum_FcntB` covers `[60, 120)` cleanly with `S1 = 3306`, `S2 = 1024224`, `D = 3993096`, `2HP = 7257600`, `D/(2HP) = 166379/302400`, `lev 64 120 3 = 31956480`.
- **(c) `P0839Gen.lean` (cross-block gluing):** `keep_iff_of_agree`, `X0_scale_gt`, `Lset_sum_lt`, `bmark`, `rejected_low`, `rejected_high`, `rej_level_aug` (base case `c0 * w`, adding `B = (u + J + 1)^2` per level), `Ebd`, `Ainf_infinite`, `aseq_scf`, `partialDensity_ge`, and `Filter.le_limsup_of_frequently_le` all confirmed sound.
- **(d) `P0867Upper.lean` & `P0839Upper.lean`:** `pair_window` (incl. `x = 0`), `rec_bound`, `log_sq_le`, `adenwalla_explicit`, `csf_initSeg`, `partialDensity_eq`, `upperDensity_le_two_thirds` all confirmed sound.
- **(e) `UpstreamPin.lean`:** Exact SHA-256 matches to `verification/upstream/{867,839,Density}.lean` at commit `eaef1164e46409d504791834b49da8428f8b0db0`; all definitions pinned by `rfl`; all theorem statements match verbatim with no weakened hypotheses.

---

## Phase 5 Hostile Manuscript Referee Review

**Conducted:** 2026-12-29 by an independent AI Hostile Manuscript Referee subagent (`f29625ad`) inspecting `main.pdf`, `main.tex`, `refs.bib`, `QL-0048/index.md` (originally drafted as provisional `QL-0044`), `NOVELTY_AND_PRIORITY.md`, `UpstreamPin.lean`, `SUMMARY.txt`, and `structure_c15d.json`.

**Verdict:** **`ACCEPT WITH MINOR FIXES`** (`0 CRITICAL`, `2 MAJOR`, `9 MINOR`, `4 NIT`). All core mathematics, exact rational arithmetic, Lean theorems, `lean4checker` replay, Appendix A table parity, competitive framing, and AI disclosure passed independent spot-checks.

### Findings & Resolutions Applied
1. **`[MAJOR]` Remark 4.2 wrong multiplier (`420P`):** Fixed to `2HP = 120P = 7,257,600` (covering `m = 420` and `m = 2520`).
2. **`[MAJOR]` Stale `lean_pipeline_summary.txt` (`UPSTREAM_PIN exit=1`):** Deleted stale intermediate log (and redundant `lean4checker_Erdos867839.log`); `SUMMARY.txt` and `upstream_pin.log` reflect the clean passing run (`14/14` axioms, `exit=0`).
3. **`[MINOR]` Theorem 1.5 missing `P > 0` and `S_2 <= m S_1 + HP` (`D >= 0`):** Added explicitly in `main.tex`.
4. **`[MINOR]` Disjoint-gaps injectivity for `|M_2(s)| <= |Rej(s)|`:** Added explicit disjoint-open-gap sentence in Section 4.2.
5. **`[MINOR]` `card_le_markers_gen` key phrasing:** Clarified as `(j, p) in {0,...,J}^2` (length `j`, 0-based left offset `p`).
6. **`[MINOR]` `A_inf` infinitude deduction:** Added `|A_inf ∩ [0, N_t)| >= q_t (D - 1/t) >= q_t > t` in Section 5.3.
7. **`[MINOR]` Figure 1 dashed line overlapping bar labels:** Added opaque white `bbox` behind bar value labels and set `zorder=1` on the dashed line; regenerated `density_progression.pdf/.png`.
8. **`[MINOR]` Unreferenced `Figure 1` / `Table 4` in prose:** Added explicit prose references in Sections 2.2 and 6.1.
9. **`[MINOR]` `lean_gen.py` check log & placeholder repo URL in `QL-0048/index.md`:** Added standalone `verification/logs/lean_gen_regen.log`, updated `SUMMARY.txt` and `QL-0048/index.md`, and marked the repo link explicitly as a placeholder URL prior to push (to be updated upon publication per `docs/PUBLICATION_CHECKLIST.md`).
10. **`[MINOR]` Narosky `rd24pq` functional phrasing:** Aligned `main.tex`, `refs.bib`, and `NOVELTY_AND_PRIORITY.md` to state *upper logarithmic density `<= 0.6165015635`*.
11. **`[MINOR]` Appendix B existential `C` phrasing:** Clarified that `C = 35,949,576` and the Corollary 1.2 threshold are read from the proof terms (`Theorem 1.1` existentially quantifies `C`).
12. **`[NIT]` Figure 2 `Coppersmith--Phillips` double hyphen:** Replaced with en-dash `Coppersmith–Phillips` and regenerated `band_profile.pdf/.png`.
13. **`[NIT]` Section 3.3(4) summation range:** Written explicitly as `\sum_{j=2}^{7}` with indicator `\mathbf{1}_{\lfloor k/j \rfloor \in [15,60)}`.
14. **`[NIT]` `refs.bib` problem-category framing:** Clarified finite/natural-upper-density phrasing on `ewdrj4`, `a9mcp6`, and `bzrw6i`.
15. **`[NIT]` Minor LaTeX underfull boxes:** Cosmetic only; left as-is (zero errors, zero missing characters, zero overfull boxes, zero undefined refs/citations).

All affected artifacts (`band_profile.*`, `density_progression.*`, `main.pdf`, `main_standalone.tex`, `quanalabs-ql0048` build + `ql0048-site.patch`, `MANIFEST.sha256`, and `zenodo/erdos-867-839-supplement-v1.0.0.zip` + `.sha256`) were rebuilt and re-verified after these fixes. On 2026-12-28 (post-audit), the Quana Labs entry was relocated from provisional `QL-0044` to `QL-0048` after `QL-0044`–`QL-0047` were allocated to Tekken 4; `quanalabs-ql0048` passed strict check and build, `ql0048-site.patch` was regenerated, and `MANIFEST.sha256` / Zenodo ZIP / `fresh-repro/` were refreshed.
