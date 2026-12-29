# Erdős Problems #867 and #839 — v3.0.0 (`QL-0048`)

Lean 4.27.0 kernel-verified formalization, `lean4checker` replay (8/8), first-principles HiGHS Karp LP builder, independent Python/Rust verifiers, and standalone manuscript for **Chandler Snively (Quana Labs)**, *Triple-Resonance Lower Bounds of 166729/302400 for Erdős Problems #867 and #839*.

> **Status:** Released `v3.0.0` (28 December 2026). **Not peer reviewed.** Substantial AI assistance was used; see Appendix A of `manuscript/main.pdf`. Preserves `v2.0.2` (`166379/302400`, `C = 118`) and archival `v1.0.0` tags and release assets.

## Headline Results

| Claim | Value | Verification Tier |
| --- | --- | --- |
| Finite lower bound (#867), all `N : ℕ` | `f(N) ≥ (166729/302400) N − 169` (`≈ 0.551352513228 N − 169`) | **Lean 4.27.0 + `lean4checker` (8/8, `146.2 s`), `rfl`-pinned** |
| Strictly beats `QL-0048` v2.0.2 (`c15d`) | `+1/864` (`+350/302400 ≈ +0.001157407`) | **Lean 4.27.0 (`erdos867_v3_beats_c15d`)** |
| Strictly beats Jordi Lores (`1380992183/2508226560`) | `+9624173/12541132800 ≈ +0.000767408587` (and `C = 169 < 209`) | **Lean 4.27.0 (`erdos867_v3_beats_lores`)** |
| Explicit `20 f(N) > 11 N` (pure Lean) | All `N ≥ 124,953` (`4.84×` lower than v2's `604,801`) | **Lean 4.27.0 + `lean4checker`** |
| Explicit `20 f(N) > 11 N` (`+ small_n_rust`) | All **`N ≥ 40,449`** (`13,043` lower than Lores's `53,492`!) | `847` Rust CSF-verified sets on $E \cup (N/2, N]$ (`0.15 s`) + Lean tail |
| Infinite upper density (#839) | `upperDensity(range a) ≥ 166729/302400` | **Lean 4.27.0 + `lean4checker`, `rfl`-pinned** |
| New non-`1/5` spine family (`sp29_144`) | `238979/435456 ≈ 0.548801715902` (beats Ameztoy `0.548642`) | Exact Python `verify_interval.py` (`0` violations) |

## Quick Reproduction

```bash
python3 verification/make_manifest.py --check
python3 verification/source_scan.py
python3 computation/verify_interval.py computation/data/tr_166729_302400.json
python3 computation/build_triple_resonance.py
python3 computation/tight_error.py computation/data/tr_166729_302400.json
cd computation/small_n_rust && cargo build --release && ./target/release/small_n_check ../data/tr_166729_302400.json cover 40449 124953
```

For full Lean 4.27.0 rebuild and `lean4checker` replay:

```bash
FETCH_CACHE=1 LEAN_NUM_THREADS=1 LEAN4CHECKER=/path/to/lean4checker bash verification/run_all.sh
```

## License

- Code (`lean/`, `computation/`, `verification/`): **Apache-2.0** (`LICENSE`).
- Manuscript, documentation, figures, and data (`manuscript/`, `computation/data/`): **CC BY 4.0** (`LICENSE-CC-BY-4.0.md`).
