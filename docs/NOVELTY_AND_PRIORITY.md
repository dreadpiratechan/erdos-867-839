# Novelty and Priority Assessment: Erdős Problems #867 and #839

**Prepared:** 2026-12-28 (UTC-8)  
**Author of this release:** Chandler Snively, Quana Labs  
**Baseline formalization completion date (local research history):** 2026-10-23 (`construction_G120_Q144_c15d.json`, `P0867Q144d*.lean`, `P0839Q144d.lean`)  
**Scope:** Independent literature, repository, registry, and machine-generated-result audit for both the finite consecutive-sum-free problem (Erdős #867) and the infinite sum-of-consecutive-free sequence problem (Erdős #839).

---

## Executive Verdict

A **December 2026 wave of competing results** appeared between the completion of our Lean formalization (2026-10-23) and this publication audit (2026-12-28). As of 2026-12-28, the honest, defensible priority position for our baseline constant $\rho_{\mathrm{QL}} = 166379/302400 \approx 0.550195105820$ is:

1. **Finite problem (#867), unconditionally verified in Lean:** **Strongest known public, Lean-kernel-verified lower bound** (`166379/302400 = 0.550195105820`, Lean 4.27.0, zero `sorry`, standard axioms only, checked with `lean4checker`), exceeding Iban Ameztoy's Lean 4.32.0 bound (`1061819/1935360 ≈ 0.548642`, Dec 21, 2026) by $+0.0015535$ and Coppersmith–Phillips (1996) (`13/24 ≈ 0.541667`) by $+2579/302400 \approx +0.0085284$.
2. **Finite problem (#867), across *all* verified (including non-Lean, private) results:** **NOT the global record.** Jordi Lores + Codex (2026-12-22, `erdosproblemaday.com/submission/gub4hu`) obtained **`1380992183/2508226560 ≈ 0.550585104641`** ($+0.0003900$ above our baseline), with an AI-refereed written proof and independent script recomputation. However, **Lores's manuscript, code, and certificates are private, and the headline Lean theorem did not finish compiling during review.**
3. **Infinite sequence problem (#839), upper-density lower bound:** **Strongest known public, Lean-kernel-verified upper-density lower bound** (`166379/302400`), proved directly via a single-pass global greedy gluing (`P0839Gen.lean` instantiated in `P0839Q144d.lean`) with zero `sorry` and standard axioms. Unformalized written transfer theorems (Yi Yu, Dec 11, 2026, Zenodo `10.5281/zenodo.25093908` / `25100983`) allow transferring uniform finite lower bounds (`f(N) ≥ ρ N - C`, or `liminf f(N)/N`) to infinite sequences, so we claim **formalization and public-verified priority**, not an unassailable global ceiling.
4. **Upper bounds (#867 / #839):** Our `P0867Upper.lean` and `P0839Upper.lean` formalize Adenwalla's $2/3 + o(1)$ bound as supporting context. **They are NOT novel:** upstream cites `anatoliiohorodnyk/lean-fc-proofs` for #867, and far sharper upper bounds exist (Coppersmith–Phillips $2/3 - 1/512$, `jakehdchoi` $2/3 - 13/3840$, DotCSV $22783/34560$, Santamaría $1771/2700$ Lean-verified, Lores $13865/21168$ LRAT-checked).
5. **Open questions of #839:** Neither $\limsup a_n/n = \infty$ nor logarithmic density $0$ is touched by this work.
6. **Temporal honesty:** We do **not** claim retroactive public priority over December 2026 submissions based on an unpublished October 2026 local repository; instead, we record both dates factually and distinguish public release dates from internal completion dates.

---

## Summary Comparison Table: Finite Lower Bounds (#867)

Let $f(N) = \max\{|A| : A \subseteq \{1,\dots,N\}\text{ consecutive-sum-free}\}$ and $c^* = \limsup_{N\to\infty} f(N)/N$.

| Year / Date | Authors / Source | Exact Lower Bound $\rho$ | Decimal | $\Delta$ vs QL | Verification & Availability |
| --- | --- | --- | --- | --- | --- |
| Trivial | Folklore / `(N/2, N]` | $1/2$ | `0.500000000` | `-0.050195` | Elementary; Lean in FC `867.lean` |
| 1993-01 | R. Freud [Fr93] (*J. Cook Math. Notes* 60, 6199–6202) | $19/36$ | `0.527777778` | `-0.022417` | Full scan read; Lean: Monticone/Aristotle (`plby/lean-proofs`, Apr 2026); Palomar `000018` |
| 1996-05 (preprint 1992-11) | D. Coppersmith & S. Phillips [CoPh96] (*SIAM J. Discrete Math.* 9(2), 173–177) | $13/24$ | `0.541666667` | `-0.008528` | Abstract, zbMATH `0851.11006`, Guy WNT 1992 `91:02`; **body paywalled/unread**; Lean: Palomar `000018` (`FC` PR #10583) |
| 2026-12 | `cakirmert` (`github.com/cakirmert/erdos-867-lower-bound`) | $1757/3240$ | `0.542283951` | `-0.007911` | Elementary mod of CP96; public, Lean 4.33.1 (`Elementary.lean`) |
| 2026-12-20 | J. Alcántara + Codex (`erdosproblemaday.com/submission/ewdrj4`) | $9407/17280$ | `0.544386574` | `-0.005809` | $f(N) \ge \rho N - 1900$; script-checked, not Lean (`PARTIAL`) |
| 2026-12 | `cakirmert` (`github.com/cakirmert/erdos-867-lower-bound`) | $151247/276480$ | `0.547044994` | `-0.003150` | 28-row certificate ($C = 90$ in Python); public, Lean 4.33.1 (`LowerBound.lean`) |
| 2026-12-21 | I. Ameztoy + Codex (`erdosproblemaday.com/submission/sw6jhv`) | $1061819/1935360$ | `0.548641596` | `-0.001554` | 37 rows on $[N/7, N)$, $C = 3900$; **Lean 4.32.0 kernel-verified** (rebuilt by EPD) |
| **2026-10-23 (local; this release)** | **C. Snively, Quana Labs (`c15d`)** | **$166379/302400$** | **`0.550195106`** | **`0`** | **Public, Lean 4.27.0 + `lean4checker`, standard axioms, FC `rfl`-pinned** |
| 2026-12-22 | J. Lores + Codex (`erdosproblemaday.com/submission/gub4hu`, `q33ekd`, `972zu7`) | $1380992183/2508226560$ | `0.550585105` | **`+0.000390`** | $f(n) \ge \rho n - 209$; **AI-refereed + script-checked; files PRIVATE; headline Lean file did NOT finish compiling** |

*Note:* Notice that our baseline beats $11/20 = 0.55$ by $59/302400 \approx 1.95 \times 10^{-4}$.

---

## Summary Comparison Table: Infinite Upper-Density Lower Bounds (#839)

Let $s = \sup \{ \overline{d}(\mathrm{range}(a)) : a \text{ strictly increasing, positive, sum-of-consecutive-free} \}$.

| Year / Date | Authors / Source | Bound on $s$ | Verification & Notes |
| --- | --- | --- | --- |
| 1993-01 | R. Freud [Fr93] | $\ge 19/36 \approx 0.527778$ | Explicit infinite-sequence section ($y = T^2$); read in full scan |
| 2026-12-11 | Yi Yu (`10.5281/zenodo.25093908`, `25100983` Thm 2) | $\ge 13/24$ (and general transfer $\ge \liminf f(N)/N$) | Written general finite-to-infinite transfer theorem; **not formalized in Lean** |
| **2026-10-23 (local; this release)** | **C. Snively, Quana Labs (`P0839Q144d.lean`)** | **$\ge 166379/302400 \approx 0.550195$** | **Lean 4.27.0 + `lean4checker`, standard axioms, FC `rfl`-pinned** |

---

## Upper Bounds Context (#867 & #839)

For completeness and accurate framing of the remaining interval $[c^*, \text{upper}]$:

- **Ordinary natural density upper bounds (valid for #867 and upper natural density of #839):**
  - Adenwalla (folklore / site): $2/3 + o(1)$. Lean formalizations: `anatoliiohorodnyk/lean-fc-proofs` (cited by FC `867.lean`) and our `P0867Upper.lean` / `P0839Upper.lean`.
  - Coppersmith & Phillips (1996) [CoPh96]: $2/3 - 1/512 = 1021/1536 \approx 0.664714$ (+ $\log N$; preprint Nov 1992 had $1/896$ per Guy WNT 1992 and $1/3584$ per Freud p. 6201).
  - `jakehdchoi` (FC PR #9696): $2/3 - 13/3840 \approx 0.663281$ (Lean).
  - DotCSV (2026-12-18): $22783/34560 \approx 0.659230$ (SAT).
  - Jesús Sánchez Santamaría (2026-12-21/22, `erdosproblemaday.com/submission/a9mcp6`): $1771/2700 \approx 0.655926$ (v2.0.0 replays SAT refutations in the **Lean kernel**, standard axioms).
  - Jordi Lores (2026-12-22, `erdosproblemaday.com/submission/bzrw6i`): $13865/21168 \approx 0.654998$ (CaDiCaL + `cake_lpr` formally verified LRAT checker; $+27(1+\lfloor\log_{64} n\rfloor)$).
- **Upper logarithmic density bounds for #839 (different functional, not directly comparable to #867; also bounds lower natural density):**
  - Yi Yu (`zenodo.24738718`, `24804903`, `25093908`, `25100983`): $9/14$, $137/215$, $0.6328504$, plus floor-sequence obstructions.
  - Iban Ameztoy (`yf4s68`): $730/1149 \approx 0.635335$ (for $k\in\{2,3\}$).
  - Jordi Lores (`vgx48d`, `7s27im`): $0.6323481279$ and $0.6183978119$.
  - Leandro Narosky (2026-12-28, `rd24pq`): upper logarithmic density $\le 0.6165015635$ (for $k\in\{2,3,4\}$).
- **Reciprocal-sum lower bounds for #839:** DotCSV (`7beev2`), Fernando Moreno Ruiz (`m5bcbc`), Víctor Muñoz (`ai2a4g`).

---

## Upstream `google-deepmind/formal-conjectures` & Palomar Registry Status

Checked at exact `main` commit `eaef1164e46409d504791834b49da8428f8b0db0` (2026-12-28):

- **`FormalConjectures/ErdosProblems/867.lean`:**
  - `erdos_867` (disproof of $N/2 + O(1)$): marked `formal_proof` at `plby/lean-proofs` (Freud $19/36$, Apr 2026).
  - `erdos_867.variants.adenwalla`: marked `formal_proof` at `anatoliiohorodnyk/lean-fc-proofs`.
  - `erdos_867.variants.freud` and `erdos_867.variants.coppersmith_phillips_lower_bound`: linked on 2026-12-17 via PR #10583 to **`PALOMAR-2026-12-15-000018`** (Skyler Niedzielski, `ChironTheCentaur/formal-conjectures-proofs`, bundle `AdditiveComplementsDistancesAndRamseyI`, Lean 4.35.0, commit `7d4eaab86231d7713825c2097e1280beb2075930`). Both declarations remain `sorry` in `main` itself.
  - `erdos_867.variants.coppersmith_phillips_upper_bound`: still open (no linked formal proof in `867.lean`).
- **`FormalConjectures/ErdosProblems/839.lean`:**
  - Both `erdos_839.parts.i` ($\limsup a_n/n = \infty$) and `erdos_839.parts.ii` (`HasLogDensity (range a) 0`) remain open (`sorry`).
  - Contains a `TODO` comment explicitly noting: *"Formalize the additional material on the possible lower limit, reciprocal-sum growth, upper-density constructions, and the links with Erdős Problems 359 and 867."* Our `P0839Q144d.lean` and `P0839Upper.lean` directly address the upper-density construction part of this TODO.

---

## Sources Accessed vs. Unresolved Literature Gaps

**Directly accessed & verified:**
- Freud (1993) [Fr93]: full scanned PDF (`webhomes.maths.ed.ac.uk/cook/iss_no60.PDF`, pp. 6199–6202), read visually in local research log (2026-10-23).
- Coppersmith & Phillips (1996) [CoPh96]: full SIAM abstract via Crossref API (`10.1137/S0895480193244139`) and IBM Research page; zbMATH review `Zbl 0851.11006`; cross-check with Freud p. 6201 and Guy WNT 1992 `91:02` (`wcnt-problems-1992.pdf`).
- `erdosproblems.com/867`, `/forum/thread/867`, `/839`.
- `erdosproblemaday.com/problem/867`, `/problem/839`, and individually opened submissions `gub4hu`, `sw6jhv`, `ewdrj4`, `a9mcp6`, `bzrw6i`, `rd24pq` (other submission IDs mentioned for context — `q33ekd`, `972zu7`, `yf4s68`, `vgx48d`, `7s27im`, `7beev2`, `m5bcbc`, `ai2a4g` — are taken from the `/problem/867` and `/problem/839` listing pages).
- `cakirmert/erdos-867-lower-bound`: `README.md` and `PROOF.md` read verbatim.
- `google-deepmind/formal-conjectures`: `867.lean`, `839.lean`, `Density.lean` pinned at `eaef1164e46409d504791834b49da8428f8b0db0`, plus PR #10583 and `PALOMAR-2026-12-15-000018-v1.json`.
- Zenodo API metadata for Yi Yu (`25100983`, `25093908`, `24804903`, `24738718`).
- OEIS JSON API for `A403276`.

**Unresolved literature gaps (explicitly NOT claimed as read):**
1. **Body of Coppersmith & Phillips (1996) [CoPh96]:** Behind SIAM paywall / Cloudflare 403; no open-access copy found via Unpaywall or OpenAlex. Secondary evidence (`cakirmert/PROOF.md` quoting Table 1's first interval `(1/5, 2/9]` mod 16, zbMATH `0851.11006`, Freud p. 6201, Guy WNT 1992 `91:02`, and the SIAM abstract) uniformly gives $13/24$ as the lower bound, not higher.
2. **Guy, *Unsolved Problems in Number Theory*, 3rd ed. (2004), Section E30:** Paywalled / lending-restricted; only the 1992 WNT draft passage was read.
3. **Erdős (1992) [Er92c], *Some of my favourite unsolved problems*:** Full paper not retrieved.
4. **Private artifacts of Jordi Lores (`gub4hu`, `1380992183/2508226560`):** Because the manuscript, code, and certificates are private, we could not independently inspect or verify Lores's construction or diagnose why its Lean theorem did not finish compiling.
5. **Palomar Registry full archive prior to newest 200 entries:** `recent.json` only serves the newest 200 entries; we verified `PALOMAR-2026-12-15-000018` directly via `entries/PALOMAR-2026-12-15-000018-v1.json`.
6. **Non-English / paywalled journals & Google Scholar "cited by":** Not exhaustively scraped due to anti-bot restrictions; arXiv, zbMATH API, OpenAlex, and Crossref showed no competing pre-2026 lower bound above $13/24$.

---

## Claims We Explicitly Make — and Do NOT Make

- **We claim:** A fully public, self-contained, Lean 4.27.0 kernel-verified (`lean4checker`-checked, standard axioms only, `rfl`-pinned to `formal-conjectures`; see `verification/logs/`) proof that $\liminf_{N\to\infty} f(N)/N \ge 166379/302400 \approx 0.550195105820$ (with explicit constant $C = 35949576$, and hence $f(N) > (11/20)N$ for all sufficiently large $N$), and that there exists an infinite sum-of-consecutive-free sequence of upper natural density $\ge 166379/302400$. We also provide a table-parametric Lean framework (`P0867Gen.lean` + `P0839Gen.lean`) that turns any certified periodic residue-band table satisfying `Erdos867Gen.Params` (even grid with full top half $[Hw, 2Hw)$, $c_0 > 0$, `hJ`, `hL`, `hQP`, `hPQ`, `hC1`, and for #839 additionally $2 \le D$) into both finite (#867) and infinite (#839) Lean theorems automatically.
- **We do NOT claim:** To hold the overall highest bound across unformalized/private work (Lores's private Dec 22, 2026 submission claims $1380992183/2508226560$), to have solved either open question of #839, to have improved the $2/3 - 1/512$ upper bound, to have read the full body of [CoPh96], or to have undergone human peer review.
