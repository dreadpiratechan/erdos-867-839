# OEIS Assessment: Exact Finite Maxima for Erdős Problem #867

**Checked:** 2026-12-28 against the live OEIS JSON API (`https://oeis.org/search?q=id:A403276&fmt=json`).

## Primary Sequence $f(N)$ ($N = 1, \dots, 40$)

Our earlier brute-force computation (`problems/0867`, 2026-10-23) produced the exact maximum cardinality $f(N)$ of a consecutive-sum-free subset $A \subseteq \{1,\dots,N\}$ for $N = 1, \dots, 40$:

```
1,2,2,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,12,12,12,13,14,14,15,15,16,17,17,17,18,19,20,20,21,22,22,23,24
```

### Match with OEIS `A403276`

- **OEIS ID:** **`A403276`**
- **Name:** *"Maximum size of a subset S of {1, ..., n} such that no sum of two or more consecutive elements of S (in increasing order) belongs to S."*
- **Author & Date:** Seiichi Manyama, **Dec 06 2026** (later extended to $n = 97$ by David Balsa on Dec 24, 2026, and to $n = 115$ by Aleznox on Dec 28, 2026, per `erdosproblems.com/867` / forum notes; JSON API revision 7 currently displays $n = 1\dots 70$).
- **Term-by-term comparison ($N = 1\dots 40$):** **0 differences** (40/40 exact match).
- **OEIS terms $N = 41\dots 70$ (from JSON API):**
  `25, 25, 25, 26, 27, 27, 28, 28, 29, 30, 30, 31, 32, 32, 33, 34, 34, 35, 36, 36, 36, 37, 38, 38, 38, 39, 40, 40, 41, 42`
- **Notable finite value:** $f(20) = 12$ (originally noted by Pomerance in [Fr93] / Guy WNT 1992).

### Recommendation

**Do NOT submit a new OEIS entry for $f(N)$, $N = 1\dots 40$.** The sequence is already published as **`A403276`** and extended beyond $N = 40$ to $N = 70+$ (reported up to $N = 115$). We should cite `A403276` in our manuscript and `erdosproblems.com` links instead.

## Optional Secondary Sequence ($K = 3$ Relaxation $f_3(N)$)

The local research workspace also contains an exact MILP table (`exact_f3_G7.tab`, $N \le 106$) for the $K = 3$ relaxation $f_3(N)$ (maximum size of $A \subseteq \{1,\dots,N\}$ with no consecutive 2-term or 3-term sum in $A$). That is a genuinely distinct sequence that did not appear in OEIS when previously searched (`N <= 30`). However:

- It is **not** part of the verified Lean theorem in this release (it is from the negative upper-bound exploration).
- Before submitting $f_3(N)$ to OEIS in the future, it should be independently cross-checked by a second exact solver (e.g., SAT/CP-SAT) without the gap-limit assumption $G = 7$, and verified against the current OEIS database.
- Therefore, **no OEIS submission is queued as part of this release.**
