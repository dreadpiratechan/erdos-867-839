# Publication Checklist and Recommended Release Order

**Target:** Combined standalone paper + formalization package + Quana Labs entry (`QL-0048`, relocated from provisional `QL-0044` after `QL-0044`–`QL-0047` were allocated to Tekken 4) for Erdős Problems #867 and #839 (`166379/302400 ≈ 0.550195105820`).  
**Date prepared:** 2026-12-28  
**Current status:** Packaged & locally audited; **nothing has been pushed, published, or submitted.**

---

## Recommended Release Order

1. **Author review & sign-off**
   - [ ] Read `manuscript/main.pdf`, `docs/NOVELTY_AND_PRIORITY.md`, and `docs/REFEREE_REPORT.md`.
   - [ ] Confirm author name/affiliation (`Chandler Snively`, `Quana Labs`, `lab@quanalabs.com`) and AI-assistance disclosure wording.
   - [x] Verified `QL-0048` is unused across `research-archive/src/data/numbers.yaml`, all 16 worktrees, and `.git/quanalabs/numbers.jsonl` (2026-12-28; `QL-0044`–`QL-0047` allocated to Tekken 4). Recheck immediately before merge.
   - [ ] *(Optional before release)* If you have institutional library access, inspect the body of Coppersmith & Phillips (1996), *SIAM J. Discrete Math.* 9(2), 173–177 (`doi:10.1137/S0895480193244139`), and update the residual-gap sentence in Section 1/2 if anything new appears.

2. **Public GitHub repository**
   - [ ] Create public repo (e.g. `quanalabs/erdos-867-839` or `quana390/erdos-867-839`).
   - [ ] Push contents of `repo/` (verified clean of local paths, `.lake/`, build artifacts, and unrelated files).
   - [ ] Tag release `v1.0.0`.
   - [ ] Verify GitHub Actions / fresh clone build (optional CI).

3. **Zenodo supplementary archive (mint DOI)**
   - [ ] Upload `zenodo/erdos-867-839-supplement-v1.0.0.zip` with metadata from `zenodo/zenodo-metadata.json`.
   - [ ] Verify SHA-256 checksum matches `zenodo/erdos-867-839-supplement-v1.0.0.zip.sha256`.
   - [ ] Record the minted DOI (`10.5281/zenodo.xxxxxxx`) and update `CITATION.cff`, `.zenodo.json`, `README.md`, and `QL-0048`.

4. **Preprint release**
   - [ ] Upload `manuscript/main.pdf` (and/or `main_standalone.tex` source) to your chosen preprint venue (e.g. arXiv `math.NT` / `math.CO` — note endorsement requirements if applicable — or Zenodo preprint / aiXiv).
   - [ ] Ensure the preprint includes the public GitHub URL and Zenodo DOI (and remains explicitly honest about Lores's private Dec 22, 2026 finite submission and AI assistance).

5. **Quana Labs archive (`QL-0048`)**
   - [ ] Apply `ql0048-site.patch` to `research-archive` `main` branch (or open PR).
   - [ ] Update placeholder URLs/DOIs in `src/content/entries/mathematics/erdos-867-839-consecutive-sum-free/index.md`.
   - [ ] Run `npm run check` and `npm run build`, then publish via standard site workflow.

6. **Community notifications & formalization links**
   - [ ] Optional: register the Lean bundle with **Palomar Registry** (`docs/FORUM_AND_FC_DRAFTS.md` §5).
   - [ ] Submit draft PR to `google-deepmind/formal-conjectures` (`839.lean` TODO + optional `867.lean` link) per §4.
   - [ ] Submit to `erdosproblemaday.com` (#867 / #839) per §3.
   - [ ] Post brief factual notes on `erdosproblems.com/forum/thread/867` (if reopened) and `/839` per §1–§2.
   - [ ] **Skip OEIS submission** for `N = 1..40` (already published as `A403276`).

---

## Pre-Release Integrity Checklist (Completed Locally)

- [x] Standalone Lean 4.27.0 project with pinned `lake-manifest.json` and NO `warn.sorry = false`.
- [x] Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `partial`, `extern`, `set_option` in all 12 proof modules (`verification/source_scan.py`).
- [x] Full clean `lake build` (12 proof modules + `Erdos867839`) + `AxiomAudit.lean` (`1,341` constants, `0` project axioms) + `UpstreamPin.lean` (`14/14` standard axioms) + `lean4checker` (`13/13` modules exit 0, `1,175 s`; see `verification/logs/SUMMARY.txt`).
- [x] Independent Rust verifier (`verify_csf`) passed on `c15d` at $m = 420$ and $m = 2520$.
- [x] Clean-room Python verifier (`verify_independent.py`) + `lean_gen.py` 6/6 byte-identity check passed in 1.0 s.
- [x] Adversarial Math Referee subagent audit (`docs/REFEREE_REPORT.md`, `PASS WITH MINOR FINDINGS`, 0 critical/major).
- [x] Publication figures generated and visually inspected (`band_profile.pdf`, `density_progression.pdf`).
- [x] Manuscript PDF (`main.pdf`, 15 pages) and `main_standalone.tex` compiled cleanly via Tectonic 0.17.0.
- [ ] Isolated `QL-0048` Astro `check` and `build` passed.
- [ ] Zenodo ZIP packaged and SHA-256 verified.
- [ ] Fresh extraction reproduction (`fresh-repro/`) passed.
- [ ] Privacy / local-path / credential scan passed across `repo/`, `ql0048-site.patch`, and Zenodo ZIP.
- [ ] Independent Hostile Manuscript Referee review completed and resolved.
