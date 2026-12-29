# Phase 3 Experiments: Structure Analysis and Untried-Grid Probes

**Date:** 2026-12-28  
**Wall-time budget:** 15 min cap (actual: 11 min 06 s, 2 parallel workers)  
**Baseline preserved:** `construction_G120_Q144_c15d.json` (`166379/302400 = 0.550195105820`)

---

## 1. Structural Discovery on `c15d` (Positive Qualitative Result)

Running `computation/analysis/analyze_structure.py` on `c15d` revealed why the table works:

- **Minimal true periods:** 7 of the 9 bands have tiny minimal periods $Q_{\min}$ dividing $144$:
  - `[15,15]` (`[1/8, 2/15)`): $Q_{\min}=72$ ($7/72$), all $0 \pmod 3$.
  - `[16,19]` (`[2/15, 1/6)`): $Q_{\min}=12$ ($3/12$), all $0 \pmod 3$.
  - `[20,23]` (`[1/6, 1/5)`): $Q_{\min}=24$ ($5/24$), all $0 \pmod 3$.
  - `[24,29]` (`[1/5, 1/4)`): $Q_{\min}=1$ ($1/1$, **all integers**).
  - `[30,31]` (`[1/4, 4/15)`): $Q_{\min}=144$ ($30/144$), all $0 \pmod 3$.
  - `[32,35]` (`[4/15, 3/10)`): $Q_{\min}=144$ ($46/144$), mixed $\bmod 3$.
  - `[36,39]` (`[3/10, 1/3)`): $Q_{\min}=12$ ($6/12$), $\{1,2\} \pmod 3$.
  - `[40,47]` (`[1/3, 2/5)`): $Q_{\min}=3$ ($2/3$), **all non-multiples of $3$**.
  - `[48,59]` (`[2/5, 1/2)`): $Q_{\min}=2$ ($1/2$), **all even integers**.
- **Top-half inclusion–exclusion overlap:** Individual $j$-term forbidden masses sum to $(1{,}024{,}224 + 1{,}207{,}296)/60480$, whereas the true union is $1{,}024{,}224/60480$. The overlap saving of $1{,}207{,}296/(2HP) = 262/1575 \approx 0.166349$ accounts for nearly one-third of the top half.

---

## 2. Time-Boxed Untried-Grid Probes (`fast8`, $Q = 72$)

Each untried grid was initialized by projecting `c15d`'s normalized band profile onto $Q = 72$ (leaving cells below $1/8$ empty) and run with parallel tempering (`R=8`, `T = 0.25–1.2`, `mpr = 1000`, `mvset = 1`, `rounds = 1500`, soft stop at `180 s` per probe).

| Probe | $G$ | $Q$ | $c_0$ | $J$ | Start density | Best density | Elapsed | Soft stop | Beats `c15d`? |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `A1_G120_Q72_c14` | 120 | 72 | 14 | 8 | `0.549732143` | **`0.550079365`** (`6931/12600`) | 180.1 s | Yes | No |
| `A2_G144_Q72_c16` | 144 | 72 | 16 | 8 | `0.547634663` | `0.549139293` | 180.2 s | Yes | No |
| `A3_G144_Q72_c17` | 144 | 72 | 17 | 8 | `0.547634663` | `0.548952822` | 180.1 s | Yes | No |
| `B1_G144_Q72_c18` | 144 | 72 | 18 | 7 | `0.547634663` | `0.548952822` | 122.9 s | No | No |
| `C1_G168_Q72_c20` | 168 | 72 | 20 | 8 | `0.546859843` | `0.549029982` | 180.1 s | Yes | No |
| `C2_G168_Q72_c21` | 168 | 72 | 21 | 7 | `0.546859843` | `0.549129189` | 125.4 s | No | No |
| `D1_G180_Q72_c20` | 180 | 72 | 20 | 8 | `0.547180335` | `0.549925044` | 180.3 s | Yes | No |
| `D2_G180_Q72_c22` | 180 | 72 | 22 | 8 | `0.547180335` | `0.549925044` | 180.2 s | Yes | No |

### Observations & Outcome
1. **No table exceeded `166379/302400 = 0.550195106`.** Accordingly, `c15d` remains the promoted Lean-verified headline result.
2. **Spontaneous left-edge convergence near $1/8$:** In `A1_G120_Q72_c14`, cell $14$ stayed empty while cells $\ge 15$ reached `0.550079365` (`= 6931/12600`, previously only seen at $Q = 144$ as `c15c` — notable as a half-period representation of that intermediate level, though not formally certified here since it does not beat `c15d`). Similarly, in both `D1_G180_Q72_c20` and `D2_G180_Q72_c22`, cells below $23$ ($23/180 \approx 0.1278 \approx 1/8$) stayed empty and both reached `0.549925044`.
3. **Diagnostic takeaway:** Reaching beyond `0.5502` within the periodic residue-band framework likely requires either larger moduli/non-uniform cell boundaries (consistent with Lores's reported denominator $2^{15} \cdot 3^7 \cdot 5 \cdot 7 = 2{,}508{,}226{,}560$) or longer targeted optimization beyond a 3-minute budget.
