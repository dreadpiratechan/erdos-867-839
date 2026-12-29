# Erdős Problems #867 and #839 — v2.0.1 (`QL-0055`)

Compact Lean 4.27.0 formalization, sharp explicit finite error-term analysis, independent Python/Rust verifiers, and standalone manuscript for **Chandler Snively (Quana Labs)**, *Sharp Finite Error Terms and a Compact Lean Formalization for Erdős Problems #867 and #839*.

> **Status:** Public release v2.0.1 (`QL-0055`, 29 December 2026; relocated from provisional `QL-0048` after `QL-0044..QL-0054` were allocated to concurrent Quana Labs series). **Not peer reviewed.** Substantial AI assistance was used; see Appendix A of `manuscript/main.pdf`. Preserves `v1.0.0` and `v2.0.0` tags for archival history.

## Headline Results

| Claim | Value | Verification Tier |
| --- | --- | --- |
| Finite lower bound (#867), all `N : ℕ` | `f(N) ≥ (166379/302400) N − 118` | **Lean 4.27.0 + `lean4checker` (8/8), `rfl`-pinned** |
| Explicit `20 f(N) > 11 N` (Lean) | All `N ≥ 604,801` | **Lean 4.27.0 + `lean4checker`** |
| Infinite upper density (#839) | `upperDensity(range a) ≥ 166379/302400` | **Lean 4.27.0 + `lean4checker`, `rfl`-pinned** |
| Exact full-period error constant (`L = 1,814,400`) | `C = 83` (`76 + 6.9912`) | Exact Python `Fraction` (`tight_error.py`) |
| Explicit `20 f(N) > 11 N` (covering) | All `N ≥ 154,823` | `7,005` Rust CSF-verified sets (`small_n_rust`) + `C = 118` tail |
| Distinct campaign discoveries | `443549/806400`, `126353/230400`, `529841/967680` | Exact Python `verify_interval.py` (`0` violations) |

Compared to v1.0.0 (`C = 35,949,576`, 12 proof modules, 5,135 lines, ~7 GB peak RAM, 1,175 s `lean4checker`), v2.0.0 cuts the Lean-verified error constant by **304,657×** (`C = 118`, **1.77× tighter** than Jordi Lores's reported `C = 209` for his private Dec 22, 2026 construction `1380992183/2508226560`), shrinks the Lean codebase to **7 proof modules / 3,425 lines** (`< 400 MB` RAM), and accelerates full `lean4checker` replay by **~6×**.

## Quick Reproduction

```bash
python3 verification/make_manifest.py --check
python3 verification/source_scan.py
python3 computation/verify_interval.py computation/data/c15d_min.json
python3 computation/tight_error.py computation/data/c15d_min.json
cd computation/small_n_rust && cargo build --release && ./target/release/small_n_check ../data/c15d_min.json cover 154823 604800
```

For full Lean 4.27.0 rebuild and `lean4checker` replay:

```bash
FETCH_CACHE=1 LEAN_NUM_THREADS=1 LEAN4CHECKER=/path/to/lean4checker bash verification/run_all.sh
```

## License

- Code (`lean/`, `computation/`, `verification/`): **Apache-2.0** (`LICENSE`).
- Manuscript, documentation, figures, and data (`manuscript/`, `computation/data/`): **CC BY 4.0** (`LICENSE-CC-BY-4.0.md`).
