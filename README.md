# Erdős Problems #867 and #839 — Lean-Verified $166379/302400$ Lower Bounds

Standalone manuscript, Lean 4.27.0 formalization, exact periodic residue-band construction, and independent verification suite for **Erdős Problems #867** (finite consecutive-sum-free sets) and **#839** (infinite sum-of-consecutive-free sequences).

**Author:** Chandler Snively, Quana Labs (`lab@quanalabs.com`)  
**Release date:** 28 December 2026 (baseline Lean formalization completed locally 23 October 2026)  
**Status:** Not peer reviewed; developed with substantial AI assistance (see `docs/PROVENANCE.md` and `manuscript/main.tex` Appendix B).

---

## Main Verified Results

For the verbatim definitions pinned by `rfl` to `google-deepmind/formal-conjectures` commit `eaef1164e46409d504791834b49da8428f8b0db0`:

1. **Finite lower bound (#867, `Erdos867Q144d.erdos867_density_166379_302400`):**
   There exists $C \in \mathbb{R}$ ($C = 3{,}993{,}096 + 31{,}956{,}480 = 35{,}949{,}576$ in Lean) such that for every $N \in \mathbb{N}$ there is a consecutive-sum-free subset $A \subseteq \{1,\dots,N\}$ with
   $$|A| \ge \frac{166379}{302400}\,N - C \approx 0.550195105820\,N - C.$$
   In particular, $f(N) > \frac{11}{20}N$ for all sufficiently large $N$ (`Upstream867.upstream_eventual_11_20`).
2. **Infinite upper-density lower bound (#839, `Erdos839Q144d.erdos839_upper_density_166379_302400`):**
   There exists a strictly increasing positive sequence $a : \mathbb{N} \to \mathbb{N}$ satisfying `SumOfConsecutiveFree a` with upper natural density $\overline{d}(\mathrm{range}(a)) \ge 166379/302400$.
3. **Matching $2/3$ upper bound (Adenwalla, formalized):** `Erdos867Upper.erdos_867.variants.adenwalla` and `Erdos839Upper.upperDensity_le_two_thirds`.
4. **Unified table-parametric transfer:** `Erdos867Gen.density` (`P0867Gen.lean`) and `Erdos839Gen.erdos839_gen` (`P0839Gen.lean`) convert any admissible periodic residue-band table satisfying `Erdos867Gen.Params` into both finite and infinite Lean theorems automatically.

### Honest Priority Context (as of 28 December 2026)

- **Strongest known public, Lean-kernel-verified lower bound** for both #867 and #839 (exceeding Coppersmith–Phillips's $13/24 \approx 0.541667$ and Iban Ameztoy's Lean 4.32.0 bound $1061819/1935360 \approx 0.548642$).
- **Not the global maximum across private/non-Lean finite #867 work:** Jordi Lores (22 December 2026, `erdosproblemaday.com/submission/gub4hu`) reports $1380992183/2508226560 \approx 0.550585$ via private files and an AI-refereed written proof whose headline Lean file did not finish compiling during review.
- **Open questions untouched:** Both main questions of Erdős #839 ($\limsup a_n/n = \infty$ and logarithmic density $0$) remain open.
- **OEIS:** Exact values of $f(N)$ for $N = 1,\dots,40$ match OEIS `A403276` (Seiichi Manyama, 6 December 2026).

See [`docs/NOVELTY_AND_PRIORITY.md`](docs/NOVELTY_AND_PRIORITY.md) for the complete competitive audit and unresolved literature gaps (including the paywalled body of Coppersmith–Phillips 1996).

---

## Repository Layout

| Path | Description |
| --- | --- |
| `manuscript/` | LaTeX source (`main.tex`, `main_standalone.tex`, `refs.bib`), figures (`figures/`), and compiled `main.pdf` |
| `lean/` | Standalone Lean 4.27.0 / Mathlib project (`12` proof modules, strict `lakefile.toml`, pinned `lake-manifest.json`) |
| `computation/data/` | `construction_G120_Q144_c15d.json` (`166379/302400`), progression tables, and Freud/$13/24$ oracles |
| `computation/verify_independent.py` | Clean-room standard-library Python exact verifier + literal interval checks + controls |
| `computation/verify_csf/` | Independent Rust verifier (two greedy builders, window checker, maximality test) |
| `computation/lean_gen.py` | Generator producing the 6 kernel-checked Lean modules from any admissible JSON table |
| `computation/analysis/` | Period/overlap structural analysis (`analyze_structure.py`, `structure_c15d.json`) |
| `verification/` | `AxiomAudit.lean`, `source_scan.py`, `make_upstream_pin.py`, `number_checks.py`, `run_all.sh`, `make_manifest.py`, pinned `upstream/`, generated `UpstreamPin.lean`, and `logs/` |
| `docs/` | `NOVELTY_AND_PRIORITY.md`, `REFEREE_REPORT.md`, `PROVENANCE.md`, `PHASE3_EXPERIMENTS.md`, `OEIS_ASSESSMENT.md`, `FORUM_AND_FC_DRAFTS.md`, `PUBLICATION_CHECKLIST.md` |

---

## Quick Verification & Reproduction

### 1. Fast non-Lean checks (seconds)
```bash
python3 verification/make_manifest.py --check
python3 verification/source_scan.py
python3 verification/number_checks.py
python3 computation/verify_independent.py computation/data/construction_G120_Q144_c15d.json \
  --expect 166379/302400 --build-scales 1 2 --window-scales 4 10
```

### 2. Independent Rust verifier (seconds)
```bash
cd computation/verify_csf && cargo build --release
./target/release/csf ../data/construction_G120_Q144_c15d.json 420
./target/release/csf ../data/construction_G120_Q144_c15d.json 2520
```

### 3. Full Lean 4.27.0 build, axiom audit, upstream pin, and optional `lean4checker`
Each certificate module `P0867Q144dF1..F3` peaks at roughly **6.6–7.1 GB RAM** (including ~3 GB for Mathlib), so keep `LEAN_NUM_THREADS=1` unless you have ample memory:
```bash
FETCH_CACHE=1 LEAN_NUM_THREADS=1 bash verification/run_all.sh
# Optionally add LEAN4CHECKER=/path/to/lean4checker (built with Lean v4.27.0)
```

---

## Licenses

- **Code** (Lean, Python, Rust, shell): Apache License 2.0 (`LICENSE`).
- **Manuscript, documentation, figures, and data tables:** Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0.md`).
- **Upstream vendored files** (`verification/upstream/`): Apache License 2.0 (`google-deepmind/formal-conjectures`, see `NOTICE`).
