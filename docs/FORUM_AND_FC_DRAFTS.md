# Draft Contributions for Forums, Registries, and Upstream Repositories

> **STATUS: DRAFT ONLY — DO NOT POST, SUBMIT, OR OPEN PRS WITHOUT AUTHOR APPROVAL.**  
> All drafts reflect verified facts as of 2026-12-28. Before submitting, fill in `<REPO_URL>`, `<ZENODO_DOI>`, `<PAPER_PDF_URL>`, and confirm the final Lean audit numbers from `verification/logs/`.

---

## 1. `erdosproblems.com/forum/thread/867` Comment Draft

*(Note: new comments on #867 were reported suspended in Oct 2026; check current thread status before posting.)*

> **Public Lean-verified lower bound $\liminf f(N)/N \ge 166379/302400 \approx 0.550195$**
>
> We release a self-contained, Lean 4.27.0 kernel-verified proof (zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, rechecked with `lean4checker` and definitionally pinned via `rfl` to `google-deepmind/formal-conjectures` commit `eaef1164e46409d504791834b49da8428f8b0db0`) showing that there exists an absolute constant $C$ such that for every $N \in \mathbb{N}$ there is a consecutive-sum-free subset $A \subseteq \{1,\dots,N\}$ with
> $$|A| \ge \frac{166379}{302400} N - C \approx 0.550195105820\, N - C.$$
> In particular, $f(N) > \frac{11}{20} N$ for all sufficiently large $N$.
>
> The construction is a 9-band periodic residue table on $G = 120$ cells with period $Q = 144$ and $c_0 = 15$ ($J = 7$, $P = 60480$), originally discovered and Lean-verified locally on 2026-10-23, independently verified in Python and Rust (exact `(C1)` 45/45 triples disjoint; greedy sets up to $N = 43{,}545{,}600$ with 0 violations and exact offset $-22$), and accompanied by a table-parametric Lean framework (`P0867Gen.lean` + `P0839Gen.lean`) that transfers any certified table to both #867 and #839.
>
> **Context relative to December 2026 results:**
> - Stronger than all earlier public Lean-verified bounds, including Freud ($19/36$), Coppersmith–Phillips ($13/24$), `cakirmert` ($1757/3240$ and $151247/276480$), and Iban Ameztoy ($1061819/1935360$, Lean 4.32.0, Dec 21, 2026).
> - **Not the global maximum across private/non-Lean submissions:** Jordi Lores (Dec 22, 2026, `erdosproblemaday.com/submission/gub4hu`) reports $1380992183/2508226560 \approx 0.550585$ via AI-refereed written proof and script checking (files private; headline Lean file did not finish compiling during review).
> - Exact small values $f(1),\dots,f(40)$ match OEIS `A403276` (Seiichi Manyama, Dec 6, 2026).
>
> Links: Preprint `<PAPER_PDF_URL>` · Repository `<REPO_URL>` · Zenodo `<ZENODO_DOI>`

---

## 2. `erdosproblems.com/forum/thread/839` Comment Draft

> **Public Lean-verified infinite sum-of-consecutive-free sequence of upper density $\ge 166379/302400 \approx 0.550195$**
>
> As a companion to the finite #867 construction above, we release a Lean 4.27.0 kernel-verified proof (`P0839Gen.lean` + `P0839Q144d.lean`, zero `sorry`, standard axioms only, `rfl`-pinned to `google-deepmind/formal-conjectures` commit `eaef1164e46409d504791834b49da8428f8b0db0`) that there exists a strictly increasing positive sequence $a : \mathbb{N} \to \mathbb{N}$ satisfying `Erdos839.SumOfConsecutiveFree a` whose range has upper natural density
> $$\overline{d}(\mathrm{range}(a)) \ge \frac{166379}{302400} \approx 0.550195105820.$$
> We also include a Lean formalization of the matching $2/3$ upper bound (Adenwalla's argument, `P0839Upper.lean`). Both open questions of #839 ($\limsup a_n/n = \infty$ and logarithmic density $0$) remain completely untouched.
>
> The proof glues the finite residue-band ground sets at rapidly growing scales in a single global greedy pass, avoiding any limit argument via locality of the greedy keep-predicate (`keep_iff_of_agree`). This exceeds Freud's $19/36$ and formalizes in Lean a stronger bound than Yi Yu's unformalized written transfer of $13/24$ (`10.5281/zenodo.25093908` / `25100983`).
>
> Links: Preprint `<PAPER_PDF_URL>` · Repository `<REPO_URL>` · Zenodo `<ZENODO_DOI>`

---

## 3. `erdosproblemaday.com` Submission Draft (for #867 and #839)

- **Problem:** Erdős #867 (and companion #839)
- **Claim type:** Partial result (quantitative lower bound, Lean 4.27.0 kernel-verified, public artifacts)
- **Exact statement:**
  1. (#867) There exists $C \in \mathbb{R}$ such that for every $N \in \mathbb{N}$, there exists a consecutive-sum-free $A \subseteq \{1,\dots,N\}$ with $|A| \ge \frac{166379}{302400} N - C$ (hence $f(N) > \frac{11}{20}N$ eventually).
  2. (#839) There exists a strictly increasing positive sum-of-consecutive-free sequence $a : \mathbb{N} \to \mathbb{N}$ with upper natural density $\overline{d}(\mathrm{range}(a)) \ge \frac{166379}{302400}$ (and every such sequence has $\overline{d}(\mathrm{range}(a)) \le \frac{2}{3}$).
- **Honest comparison note:** Lower than Jordi Lores's private, non-Lean-complete submission `gub4hu` (`1380992183/2508226560 ≈ 0.550585`, Dec 22, 2026) for finite #867, and higher than Iban Ameztoy's Lean-verified `sw6jhv` (`1061819/1935360 ≈ 0.548642`, Dec 21, 2026). All sources, construction JSON, Python/Rust verifiers, Lean proofs, and `lean4checker` logs are public under open licenses.
- **Note on dates:** Local Lean formalization completed 2026-10-23; publicly packaged and audited 2026-12-28.
- **AI disclosure:** Include the exact AI-assistance statement from the paper appendix.

---

## 4. `google-deepmind/formal-conjectures` PR Draft

**Target files:** `FormalConjectures/ErdosProblems/839.lean` (primary: add `variants` section addressing the upper-density construction TODO; leave `parts.i` and `parts.ii` as `sorry`) and optionally `FormalConjectures/ErdosProblems/867.lean` (add docstring cross-reference / `variants.quana_166379_302400` link if maintainers welcome quantitative records beyond `coppersmith_phillips_lower_bound`).

**PR Title:** `feat(ErdosProblems/839,867): link Lean-verified 166379/302400 upper-density and finite lower bounds`

**PR Body:**
```markdown
This PR documents and links a standalone, kernel-verified Lean 4.27.0 formalization
(zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only,
rechecked with `lean4checker`) for the quantitative lower bounds of Erdős Problems
#867 and #839:

- **#867 (finite):** `∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧ (166379 / 302400 : ℝ) * N - C ≤ A.card`
  (improving on `coppersmith_phillips_lower_bound`'s `13/24`, and yielding an eventual `11/20` lower bound).
- **#839 (infinite, addresses TODO on line 76):** `∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n) ∧ StrictMono a ∧ SumOfConsecutiveFree a ∧ (166379 / 302400 : ℝ) ≤ Set.upperDensity (Set.range a)`,
  plus the matching `2/3` upper bound (`upperDensity_le_two_thirds`).

Open questions `erdos_839.parts.i` and `erdos_839.parts.ii` remain untouched (`sorry`).

### Definition fidelity
`UpstreamPin.lean` copies `Erdos867.ConsecutiveSumFree`, `Erdos839.SumOfConsecutiveFree`,
`Set.partialDensity`, and `Set.upperDensity` verbatim from commit
`eaef1164e46409d504791834b49da8428f8b0db0` and proves definitional equality by `rfl`.

### Important note
Because the certificate modules use `decide +kernel` over `Nat` bitmasks (peaking at
~6.6–7.1 GB each), we recommend linking the external repository / Palomar entry via
`formal_proof` rather than vendoring the certificate modules directly inside `formal-conjectures`.
```

---

## 5. Palomar Registry Submission Checklist

If registering the bundle with Palomar Registry (`palomar-registry.org`):
1. Upgrade or port the 12 Lean modules (if required by Palomar's current Lean version / `Comparator` policy) — verify current Palomar Policy (`github.com/PalomarRegistry/PalomarPolicy`) first.
2. Provide a clean umbrella `Challenge.lean` stating:
   - `Erdos867.ConsecutiveSumFree` + `erdos_867_lower_166379_302400`
   - `Erdos839.SumOfConsecutiveFree` + `Set.upperDensity` + `erdos_839_upper_density_166379_302400` + `erdos_839_upper_le_two_thirds`
3. Attach the exact pinned GitHub commit hash, Apache-2.0/MIT license metadata, and full AI disclosure.
4. Once registered, reference the assigned `PALOMAR-2026-XX-XXXXXX` ID in the `formal-conjectures` PR.
