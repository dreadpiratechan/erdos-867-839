import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Erdos.Proofs.IntervalDefs

/-!
# Campaign VI Flagship `L6` Theorem: `δ̄_log(A) ≤ 92 / 141`

Unconditionally proves that for **every** strictly increasing positive
`Erdos839V2.SumOfConsecutiveFree` sequence `a : ℕ → ℕ`:

  `limsup_{N → ∞} (1 / log N) * ∑_{a_n ≤ N} (1 / a_n) ≤ 92 / 141  (≈ 0.65248227)`

This beats `2 / 3` by `-0.014184` and beats Coppersmith–Phillips (`2 / 3 - 1 / 512`) by `7.2×`.

Structure:
1. Pure-Prop kernel-checked proof of the 76-variable, 237-clause, 64-lemma DRAT/RUP UNSAT core
   (`l6_unsat_core`) — zero `decide`, zero `native_decide`, zero `List`/`Array` overhead!
2. Elementary `D_2` definitions & `00 ⇒ D_2` / escape-free `d2_check` / `T_2, T_3, T_4` lemmas.
3. Exact `lcm = 24` cost check (`D_exact = 47`, attained at `r = 11, 19`).
4. `ε`-jump logarithmic accounting theorem:
   `1 ≥ (3 / 2) * limsup L_A + liminf L_{D_2}` and `liminf L_{D_2} ≥ 1 / 47`,
   yielding `δ̄_log(A) ≤ 2 / 3 - 2 / (3 * 47) = 92 / 141`.

ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `set_option`.
-/

open Filter Set Finset Real

namespace Erdos839LogUB92_141

/-! ## Part 1: Pure-Prop 64-Lemma UNSAT Core (`l6_log_best.cnf` / `l6_log_best.drat`) -/

private theorem l6_unsat_core (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 : Prop)
    (c0 : v1 ∨ v2)
    (c1 : v3 ∨ v4)
    (c2 : v4 ∨ v5)
    (c3 : v6 ∨ v7)
    (c4 : v8 ∨ v9)
    (c5 : v9 ∨ v10)
    (c6 : v10 ∨ v11)
    (c7 : v11 ∨ v12)
    (c8 : v13 ∨ v14)
    (c9 : v14 ∨ v15)
    (c10 : v15 ∨ v16)
    (c11 : v16 ∨ v17)
    (c12 : v17 ∨ v18)
    (c13 : v18 ∨ v19)
    (c14 : v21 ∨ v22)
    (c15 : v22 ∨ v23)
    (c16 : v23 ∨ v24)
    (c17 : v24 ∨ v25)
    (c18 : v27 ∨ v28)
    (c19 : v28 ∨ v29)
    (c20 : v31 ∨ v32)
    (c21 : ¬v1 ∨ ¬v2 ∨ ¬v7)
    (c22 : ¬v1 ∨ ¬v3 ∨ ¬v8 ∨ v2)
    (c23 : ¬v1 ∨ ¬v4 ∨ ¬v9 ∨ v2 ∨ v3)
    (c24 : ¬v1 ∨ ¬v5 ∨ ¬v10 ∨ v2 ∨ v3 ∨ v4)
    (c25 : ¬v2 ∨ ¬v3 ∨ ¬v9)
    (c26 : ¬v2 ∨ ¬v4 ∨ ¬v10 ∨ v3)
    (c27 : ¬v2 ∨ ¬v5 ∨ ¬v11 ∨ v3 ∨ v4)
    (c28 : ¬v3 ∨ ¬v4 ∨ ¬v11)
    (c29 : ¬v3 ∨ ¬v5 ∨ ¬v12 ∨ v4)
    (c30 : ¬v1 ∨ ¬v2 ∨ ¬v3 ∨ ¬v16)
    (c31 : ¬v1 ∨ ¬v2 ∨ ¬v4 ∨ ¬v17 ∨ v3)
    (c32 : ¬v1 ∨ ¬v2 ∨ ¬v5 ∨ ¬v18 ∨ v3 ∨ v4)
    (c33 : ¬v1 ∨ ¬v3 ∨ ¬v4 ∨ ¬v18 ∨ v2)
    (c34 : ¬v1 ∨ ¬v3 ∨ ¬v5 ∨ ¬v19 ∨ v2 ∨ v4)
    (c35 : ¬v2 ∨ ¬v3 ∨ ¬v4 ∨ ¬v19)
    (c36 : ¬v1 ∨ ¬v2 ∨ ¬v3 ∨ ¬v4 ∨ ¬v25)
    (c37 : ¬v6 ∨ ¬v7 ∨ ¬v20)
    (c38 : ¬v6 ∨ ¬v8 ∨ ¬v21 ∨ v7)
    (c39 : ¬v6 ∨ ¬v9 ∨ ¬v22 ∨ v7 ∨ v8)
    (c40 : ¬v6 ∨ ¬v10 ∨ ¬v23 ∨ v7 ∨ v8 ∨ v9)
    (c41 : ¬v6 ∨ ¬v11 ∨ ¬v24 ∨ v7 ∨ v8 ∨ v9 ∨ v10)
    (c42 : ¬v6 ∨ ¬v12 ∨ ¬v25 ∨ v7 ∨ v8 ∨ v9 ∨ v10 ∨ v11)
    (c43 : ¬v7 ∨ ¬v8 ∨ ¬v22)
    (c44 : ¬v7 ∨ ¬v9 ∨ ¬v23 ∨ v8)
    (c45 : ¬v7 ∨ ¬v10 ∨ ¬v24 ∨ v8 ∨ v9)
    (c46 : ¬v7 ∨ ¬v11 ∨ ¬v25 ∨ v8 ∨ v9 ∨ v10)
    (c47 : ¬v8 ∨ ¬v9 ∨ ¬v24)
    (c48 : ¬v8 ∨ ¬v10 ∨ ¬v25 ∨ v9)
    (c49 : ¬v6 ∨ ¬v7 ∨ ¬v8 ∨ ¬v27)
    (c50 : ¬v6 ∨ ¬v7 ∨ ¬v9 ∨ ¬v28 ∨ v8)
    (c51 : ¬v6 ∨ ¬v7 ∨ ¬v10 ∨ ¬v29 ∨ v8 ∨ v9)
    (c52 : ¬v6 ∨ ¬v7 ∨ ¬v11 ∨ ¬v30 ∨ v8 ∨ v9 ∨ v10)
    (c53 : ¬v6 ∨ ¬v7 ∨ ¬v12 ∨ ¬v31 ∨ v8 ∨ v9 ∨ v10 ∨ v11)
    (c54 : ¬v6 ∨ ¬v8 ∨ ¬v9 ∨ ¬v29 ∨ v7)
    (c55 : ¬v6 ∨ ¬v8 ∨ ¬v10 ∨ ¬v30 ∨ v7 ∨ v9)
    (c56 : ¬v6 ∨ ¬v8 ∨ ¬v11 ∨ ¬v31 ∨ v7 ∨ v9 ∨ v10)
    (c57 : ¬v6 ∨ ¬v8 ∨ ¬v12 ∨ ¬v32 ∨ v7 ∨ v9 ∨ v10 ∨ v11)
    (c58 : ¬v6 ∨ ¬v9 ∨ ¬v10 ∨ ¬v31 ∨ v7 ∨ v8)
    (c59 : ¬v6 ∨ ¬v9 ∨ ¬v11 ∨ ¬v32 ∨ v7 ∨ v8 ∨ v10)
    (c60 : ¬v7 ∨ ¬v8 ∨ ¬v9 ∨ ¬v30)
    (c61 : ¬v7 ∨ ¬v8 ∨ ¬v10 ∨ ¬v31 ∨ v9)
    (c62 : ¬v7 ∨ ¬v8 ∨ ¬v11 ∨ ¬v32 ∨ v9 ∨ v10)
    (c63 : ¬v7 ∨ ¬v9 ∨ ¬v10 ∨ ¬v32 ∨ v8)
    (c64 : ¬v6 ∨ ¬v7 ∨ ¬v8 ∨ ¬v9 ∨ ¬v39)
    (c65 : ¬v6 ∨ ¬v7 ∨ ¬v8 ∨ ¬v10 ∨ ¬v40 ∨ v9)
    (c66 : ¬v6 ∨ ¬v7 ∨ ¬v8 ∨ ¬v11 ∨ ¬v41 ∨ v9 ∨ v10)
    (c67 : ¬v6 ∨ ¬v7 ∨ ¬v8 ∨ ¬v12 ∨ ¬v42 ∨ v9 ∨ v10 ∨ v11)
    (c68 : ¬v6 ∨ ¬v7 ∨ ¬v9 ∨ ¬v10 ∨ ¬v41 ∨ v8)
    (c69 : ¬v6 ∨ ¬v7 ∨ ¬v9 ∨ ¬v11 ∨ ¬v42 ∨ v8 ∨ v10)
    (c70 : ¬v6 ∨ ¬v7 ∨ ¬v9 ∨ ¬v12 ∨ ¬v43 ∨ v8 ∨ v10 ∨ v11)
    (c71 : ¬v6 ∨ ¬v7 ∨ ¬v10 ∨ ¬v11 ∨ ¬v43 ∨ v8 ∨ v9)
    (c72 : ¬v6 ∨ ¬v7 ∨ ¬v10 ∨ ¬v12 ∨ ¬v44 ∨ v8 ∨ v9 ∨ v11)
    (c73 : ¬v6 ∨ ¬v8 ∨ ¬v9 ∨ ¬v10 ∨ ¬v42 ∨ v7)
    (c74 : ¬v6 ∨ ¬v8 ∨ ¬v9 ∨ ¬v11 ∨ ¬v43 ∨ v7 ∨ v10)
    (c75 : ¬v6 ∨ ¬v8 ∨ ¬v9 ∨ ¬v12 ∨ ¬v44 ∨ v7 ∨ v10 ∨ v11)
    (c76 : ¬v6 ∨ ¬v8 ∨ ¬v10 ∨ ¬v11 ∨ ¬v44 ∨ v7 ∨ v9)
    (c77 : ¬v7 ∨ ¬v8 ∨ ¬v9 ∨ ¬v10 ∨ ¬v43)
    (c78 : ¬v7 ∨ ¬v8 ∨ ¬v9 ∨ ¬v11 ∨ ¬v44 ∨ v10)
    (c79 : ¬v13 ∨ ¬v15 ∨ ¬v26 ∨ v14)
    (c80 : ¬v13 ∨ ¬v16 ∨ ¬v27 ∨ v14 ∨ v15)
    (c81 : ¬v13 ∨ ¬v17 ∨ ¬v28 ∨ v14 ∨ v15 ∨ v16)
    (c82 : ¬v13 ∨ ¬v18 ∨ ¬v29 ∨ v14 ∨ v15 ∨ v16 ∨ v17)
    (c83 : ¬v13 ∨ ¬v19 ∨ ¬v30 ∨ v14 ∨ v15 ∨ v16 ∨ v17 ∨ v18)
    (c84 : ¬v14 ∨ ¬v15 ∨ ¬v27)
    (c85 : ¬v14 ∨ ¬v16 ∨ ¬v28 ∨ v15)
    (c86 : ¬v14 ∨ ¬v17 ∨ ¬v29 ∨ v15 ∨ v16)
    (c87 : ¬v14 ∨ ¬v18 ∨ ¬v30 ∨ v15 ∨ v16 ∨ v17)
    (c88 : ¬v14 ∨ ¬v19 ∨ ¬v31 ∨ v15 ∨ v16 ∨ v17 ∨ v18)
    (c89 : ¬v15 ∨ ¬v16 ∨ ¬v29)
    (c90 : ¬v15 ∨ ¬v17 ∨ ¬v30 ∨ v16)
    (c91 : ¬v15 ∨ ¬v18 ∨ ¬v31 ∨ v16 ∨ v17)
    (c92 : ¬v15 ∨ ¬v19 ∨ ¬v32 ∨ v16 ∨ v17 ∨ v18)
    (c93 : ¬v16 ∨ ¬v17 ∨ ¬v31)
    (c94 : ¬v16 ∨ ¬v18 ∨ ¬v32 ∨ v17)
    (c95 : ¬v13 ∨ ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v51)
    (c96 : ¬v13 ∨ ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v52 ∨ v16)
    (c97 : ¬v13 ∨ ¬v14 ∨ ¬v15 ∨ ¬v18 ∨ ¬v53 ∨ v16 ∨ v17)
    (c98 : ¬v13 ∨ ¬v14 ∨ ¬v15 ∨ ¬v19 ∨ ¬v54 ∨ v16 ∨ v17 ∨ v18)
    (c99 : ¬v13 ∨ ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v53 ∨ v15)
    (c100 : ¬v13 ∨ ¬v14 ∨ ¬v16 ∨ ¬v18 ∨ ¬v54 ∨ v15 ∨ v17)
    (c101 : ¬v13 ∨ ¬v14 ∨ ¬v16 ∨ ¬v19 ∨ ¬v55 ∨ v15 ∨ v17 ∨ v18)
    (c102 : ¬v13 ∨ ¬v14 ∨ ¬v17 ∨ ¬v18 ∨ ¬v55 ∨ v15 ∨ v16)
    (c103 : ¬v13 ∨ ¬v14 ∨ ¬v17 ∨ ¬v19 ∨ ¬v56 ∨ v15 ∨ v16 ∨ v18)
    (c104 : ¬v13 ∨ ¬v15 ∨ ¬v16 ∨ ¬v17 ∨ ¬v54 ∨ v14)
    (c105 : ¬v13 ∨ ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v55 ∨ v14 ∨ v17)
    (c106 : ¬v13 ∨ ¬v15 ∨ ¬v16 ∨ ¬v19 ∨ ¬v56 ∨ v14 ∨ v17 ∨ v18)
    (c107 : ¬v13 ∨ ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v56 ∨ v14 ∨ v16)
    (c108 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v17 ∨ ¬v55)
    (c109 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v56 ∨ v17)
    (c110 : ¬v20 ∨ ¬v21 ∨ ¬v36)
    (c111 : ¬v20 ∨ ¬v22 ∨ ¬v37 ∨ v21)
    (c112 : ¬v20 ∨ ¬v23 ∨ ¬v38 ∨ v21 ∨ v22)
    (c113 : ¬v20 ∨ ¬v24 ∨ ¬v39 ∨ v21 ∨ v22 ∨ v23)
    (c114 : ¬v20 ∨ ¬v25 ∨ ¬v40 ∨ v21 ∨ v22 ∨ v23 ∨ v24)
    (c115 : ¬v21 ∨ ¬v22 ∨ ¬v38)
    (c116 : ¬v21 ∨ ¬v23 ∨ ¬v39 ∨ v22)
    (c117 : ¬v21 ∨ ¬v24 ∨ ¬v40 ∨ v22 ∨ v23)
    (c118 : ¬v21 ∨ ¬v25 ∨ ¬v41 ∨ v22 ∨ v23 ∨ v24)
    (c119 : ¬v22 ∨ ¬v23 ∨ ¬v40)
    (c120 : ¬v22 ∨ ¬v24 ∨ ¬v41 ∨ v23)
    (c121 : ¬v22 ∨ ¬v25 ∨ ¬v42 ∨ v23 ∨ v24)
    (c122 : ¬v23 ∨ ¬v24 ∨ ¬v42)
    (c123 : ¬v23 ∨ ¬v25 ∨ ¬v43 ∨ v24)
    (c124 : ¬v24 ∨ ¬v25 ∨ ¬v44)
    (c125 : ¬v20 ∨ ¬v21 ∨ ¬v22 ∨ ¬v51)
    (c126 : ¬v20 ∨ ¬v21 ∨ ¬v23 ∨ ¬v52 ∨ v22)
    (c127 : ¬v20 ∨ ¬v21 ∨ ¬v24 ∨ ¬v53 ∨ v22 ∨ v23)
    (c128 : ¬v20 ∨ ¬v21 ∨ ¬v25 ∨ ¬v54 ∨ v22 ∨ v23 ∨ v24)
    (c129 : ¬v20 ∨ ¬v22 ∨ ¬v23 ∨ ¬v53 ∨ v21)
    (c130 : ¬v20 ∨ ¬v22 ∨ ¬v24 ∨ ¬v54 ∨ v21 ∨ v23)
    (c131 : ¬v20 ∨ ¬v22 ∨ ¬v25 ∨ ¬v55 ∨ v21 ∨ v23 ∨ v24)
    (c132 : ¬v20 ∨ ¬v23 ∨ ¬v24 ∨ ¬v55 ∨ v21 ∨ v22)
    (c133 : ¬v20 ∨ ¬v23 ∨ ¬v25 ∨ ¬v56 ∨ v21 ∨ v22 ∨ v24)
    (c134 : ¬v21 ∨ ¬v22 ∨ ¬v23 ∨ ¬v54)
    (c135 : ¬v21 ∨ ¬v22 ∨ ¬v24 ∨ ¬v55 ∨ v23)
    (c136 : ¬v21 ∨ ¬v22 ∨ ¬v25 ∨ ¬v56 ∨ v23 ∨ v24)
    (c137 : ¬v21 ∨ ¬v23 ∨ ¬v24 ∨ ¬v56 ∨ v22)
    (c138 : ¬v26 ∨ ¬v27 ∨ ¬v50)
    (c139 : ¬v26 ∨ ¬v28 ∨ ¬v51 ∨ v27)
    (c140 : ¬v26 ∨ ¬v29 ∨ ¬v52 ∨ v27 ∨ v28)
    (c141 : ¬v26 ∨ ¬v30 ∨ ¬v53 ∨ v27 ∨ v28 ∨ v29)
    (c142 : ¬v26 ∨ ¬v31 ∨ ¬v54 ∨ v27 ∨ v28 ∨ v29 ∨ v30)
    (c143 : ¬v26 ∨ ¬v32 ∨ ¬v55 ∨ v27 ∨ v28 ∨ v29 ∨ v30 ∨ v31)
    (c144 : ¬v27 ∨ ¬v28 ∨ ¬v52)
    (c145 : ¬v27 ∨ ¬v29 ∨ ¬v53 ∨ v28)
    (c146 : ¬v27 ∨ ¬v30 ∨ ¬v54 ∨ v28 ∨ v29)
    (c147 : ¬v27 ∨ ¬v31 ∨ ¬v55 ∨ v28 ∨ v29 ∨ v30)
    (c148 : ¬v27 ∨ ¬v32 ∨ ¬v56 ∨ v28 ∨ v29 ∨ v30 ∨ v31)
    (c149 : ¬v28 ∨ ¬v29 ∨ ¬v54)
    (c150 : ¬v28 ∨ ¬v30 ∨ ¬v55 ∨ v29)
    (c151 : ¬v28 ∨ ¬v31 ∨ ¬v56 ∨ v29 ∨ v30)
    (c152 : ¬v29 ∨ ¬v30 ∨ ¬v56)
    (c153 : ¬v57 ∨ v1)
    (c154 : ¬v57 ∨ v2)
    (c155 : v7 ∨ v57)
    (c156 : ¬v58 ∨ v1)
    (c157 : ¬v58 ∨ v3)
    (c158 : ¬v58 ∨ ¬v2)
    (c159 : v8 ∨ v58)
    (c160 : ¬v59 ∨ v1)
    (c161 : ¬v59 ∨ v5)
    (c162 : ¬v59 ∨ ¬v2)
    (c163 : ¬v59 ∨ ¬v3)
    (c164 : ¬v59 ∨ ¬v4)
    (c165 : ¬v60 ∨ v2)
    (c166 : ¬v60 ∨ v4)
    (c167 : ¬v60 ∨ ¬v3)
    (c168 : v10 ∨ v59 ∨ v60)
    (c169 : ¬v61 ∨ v6)
    (c170 : ¬v61 ∨ v7)
    (c171 : v20 ∨ v61)
    (c172 : ¬v62 ∨ v6)
    (c173 : ¬v62 ∨ v8)
    (c174 : ¬v62 ∨ ¬v7)
    (c175 : v21 ∨ v62)
    (c176 : ¬v63 ∨ v6)
    (c177 : ¬v63 ∨ v10)
    (c178 : ¬v63 ∨ ¬v7)
    (c179 : ¬v63 ∨ ¬v8)
    (c180 : ¬v63 ∨ ¬v9)
    (c181 : ¬v64 ∨ v7)
    (c182 : ¬v64 ∨ v9)
    (c183 : ¬v64 ∨ ¬v8)
    (c184 : v23 ∨ v63 ∨ v64)
    (c185 : ¬v65 ∨ v24)
    (c186 : ¬v65 ∨ v25)
    (c187 : v44 ∨ v65)
    (c188 : ¬v66 ∨ v26)
    (c189 : ¬v66 ∨ v28)
    (c190 : ¬v66 ∨ ¬v27)
    (c191 : v51 ∨ v66)
    (c192 : ¬v67 ∨ v26)
    (c193 : ¬v67 ∨ v29)
    (c194 : ¬v67 ∨ ¬v27)
    (c195 : ¬v67 ∨ ¬v28)
    (c196 : ¬v68 ∨ v27)
    (c197 : ¬v68 ∨ v28)
    (c198 : v52 ∨ v67 ∨ v68)
    (c199 : ¬v69 ∨ v26)
    (c200 : ¬v69 ∨ v30)
    (c201 : ¬v69 ∨ ¬v27)
    (c202 : ¬v69 ∨ ¬v28)
    (c203 : ¬v69 ∨ ¬v29)
    (c204 : ¬v70 ∨ v27)
    (c205 : ¬v70 ∨ v29)
    (c206 : ¬v70 ∨ ¬v28)
    (c207 : v53 ∨ v69 ∨ v70)
    (c208 : ¬v71 ∨ v26)
    (c209 : ¬v71 ∨ v32)
    (c210 : ¬v71 ∨ ¬v27)
    (c211 : ¬v71 ∨ ¬v28)
    (c212 : ¬v71 ∨ ¬v29)
    (c213 : ¬v71 ∨ ¬v30)
    (c214 : ¬v71 ∨ ¬v31)
    (c215 : ¬v72 ∨ v27)
    (c216 : ¬v72 ∨ v31)
    (c217 : ¬v72 ∨ ¬v28)
    (c218 : ¬v72 ∨ ¬v29)
    (c219 : ¬v72 ∨ ¬v30)
    (c220 : ¬v73 ∨ v28)
    (c221 : ¬v73 ∨ v30)
    (c222 : ¬v73 ∨ ¬v29)
    (c223 : v55 ∨ v71 ∨ v72 ∨ v73)
    (c224 : ¬v74 ∨ v27)
    (c225 : ¬v74 ∨ v32)
    (c226 : ¬v74 ∨ ¬v28)
    (c227 : ¬v74 ∨ ¬v29)
    (c228 : ¬v74 ∨ ¬v30)
    (c229 : ¬v74 ∨ ¬v31)
    (c230 : ¬v75 ∨ v28)
    (c231 : ¬v75 ∨ v31)
    (c232 : ¬v75 ∨ ¬v29)
    (c233 : ¬v75 ∨ ¬v30)
    (c234 : ¬v76 ∨ v29)
    (c235 : ¬v76 ∨ v30)
    (c236 : v56 ∨ v74 ∨ v75 ∨ v76)
    : False := by
  have lm0 : ¬v64 ∨ ¬v24 ∨ ¬v55 := by
    by_cases hpos_0 : ¬v64
    · exact Or.inl hpos_0
    · have h_lm0_0 : v64 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v24
      · exact Or.inl hpos_1
      · have h_lm0_1 : v24 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm0_2
        have u_lm0_0 : v7 := (c181.elim (fun hl => ((hl h_lm0_0)).elim) (fun r_0 => r_0))
        have u_lm0_1 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 u_lm0_0)).elim))
        have u_lm0_2 : v21 := (c175.elim id (fun r_0 => ((u_lm0_1 r_0)).elim))
        have u_lm0_3 : ¬v63 := (c178.elim id (fun r_0 => ((r_0 u_lm0_0)).elim))
        have u_lm0_4 : v9 := (c182.elim (fun hl => ((hl h_lm0_0)).elim) (fun r_0 => r_0))
        have u_lm0_5 : ¬v8 := (c47.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm0_4)).elim) (fun r_1 => (r_1 h_lm0_1)))).elim))
        have u_lm0_6 : ¬v23 := (c44.elim (fun hl => ((hl u_lm0_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm0_4)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm0_5 r_2)).elim))))))
        have u_lm0_7 : v22 := (c15.elim id (fun r_0 => ((u_lm0_6 r_0)).elim))
        exact (c135.elim (fun hl => ((hl u_lm0_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm0_7)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm0_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm0_2)).elim) (fun r_3 => (u_lm0_6 r_3)))))))))
  have lm1 : v23 ∨ ¬v21 ∨ ¬v24 ∨ ¬v55 := by
    by_cases hpos_0 : v23
    · exact Or.inl hpos_0
    · have h_lm1_0 : ¬v23 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v21
      · exact Or.inl hpos_1
      · have h_lm1_1 : v21 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v24
        · exact Or.inl hpos_2
        · have h_lm1_2 : v24 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm1_3
          have u_lm1_0 : v22 := (c15.elim id (fun r_0 => ((h_lm1_0 r_0)).elim))
          exact (c135.elim (fun hl => ((hl h_lm1_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm1_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm1_2)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm1_3)).elim) (fun r_3 => (h_lm1_0 r_3)))))))))
  have lm2 : ¬v61 ∨ ¬v23 ∨ ¬v27 := by
    by_cases hpos_0 : ¬v61
    · exact Or.inl hpos_0
    · have h_lm2_0 : v61 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v23
      · exact Or.inl hpos_1
      · have h_lm2_1 : v23 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm2_2
        have u_lm2_0 : v6 := (c169.elim (fun hl => ((hl h_lm2_0)).elim) (fun r_0 => r_0))
        have u_lm2_1 : v7 := (c170.elim (fun hl => ((hl h_lm2_0)).elim) (fun r_0 => r_0))
        have u_lm2_2 : ¬v20 := (c37.elim (fun hl => ((hl u_lm2_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm2_1)).elim) (fun r_1 => r_1))))
        have u_lm2_3 : ¬v8 := (c49.elim (fun hl => ((hl u_lm2_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm2_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 h_lm2_2)).elim))))))
        have u_lm2_4 : v9 := (c4.elim (fun hl => ((u_lm2_3 hl)).elim) (fun r_0 => r_0))
        exact (c44.elim (fun hl => ((hl u_lm2_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm2_4)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm2_1)).elim) (fun r_2 => (u_lm2_3 r_2)))))))
  have lm3 : ¬v21 ∨ ¬v24 ∨ ¬v70 ∨ ¬v55 := by
    by_cases hpos_0 : ¬v21
    · exact Or.inl hpos_0
    · have h_lm3_0 : v21 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v24
      · exact Or.inl hpos_1
      · have h_lm3_1 : v24 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v70
        · exact Or.inl hpos_2
        · have h_lm3_2 : v70 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm3_3
          have u_lm3_0 : v27 := (c204.elim (fun hl => ((hl h_lm3_2)).elim) (fun r_0 => r_0))
          have u_lm3_1 : ¬v66 := (c190.elim id (fun r_0 => ((r_0 u_lm3_0)).elim))
          have u_lm3_2 : v51 := (c191.elim id (fun r_0 => ((u_lm3_1 r_0)).elim))
          have u_lm3_3 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm3_0)).elim))
          have u_lm3_4 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm3_0)).elim))
          have u_lm3_5 : v29 := (c205.elim (fun hl => ((hl h_lm3_2)).elim) (fun r_0 => r_0))
          have u_lm3_6 : ¬v28 := (c206.elim (fun hl => ((hl h_lm3_2)).elim) (fun r_0 => r_0))
          have u_lm3_7 : ¬v53 := (c145.elim (fun hl => ((hl u_lm3_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm3_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm3_6 r_2)).elim))))))
          have u_lm3_8 : ¬v68 := (c197.elim id (fun r_0 => ((u_lm3_6 r_0)).elim))
          have u_lm3_9 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm3_3 hl)).elim) (fun r_1 => (u_lm3_8 r_1)))).elim))
          have u_lm3_10 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm3_0)).elim))
          have u_lm3_11 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm3_5)).elim))
          have u_lm3_12 : ¬v73 := (c220.elim id (fun r_0 => ((u_lm3_6 r_0)).elim))
          have u_lm3_13 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm3_5)).elim))
          have u_lm3_14 : ¬v75 := (c230.elim id (fun r_0 => ((u_lm3_6 r_0)).elim))
          have u_lm3_15 : ¬v64 := (lm0.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm3_1)).elim) (fun r_1 => (r_1 h_lm3_3)))).elim))
          have u_lm3_16 : v23 := (lm1.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm3_1)).elim) (fun r_2 => (r_2 h_lm3_3)))))).elim))
          have u_lm3_17 : ¬v42 := (c122.elim (fun hl => ((hl u_lm3_16)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm3_1)).elim) (fun r_1 => r_1))))
          have u_lm3_18 : ¬v61 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm3_16)).elim) (fun r_1 => (r_1 u_lm3_0)))).elim))
          have u_lm3_19 : v20 := (c171.elim id (fun r_0 => ((u_lm3_18 r_0)).elim))
          have u_lm3_20 : ¬v36 := (c110.elim (fun hl => ((hl u_lm3_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_1 => r_1))))
          have u_lm3_21 : ¬v22 := (c125.elim (fun hl => ((hl u_lm3_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm3_2)).elim))))))
          exact (c126.elim (fun hl => ((hl u_lm3_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm3_16)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm3_9)).elim) (fun r_3 => (u_lm3_21 r_3)))))))))
  have lm4 : ¬v65 ∨ ¬v70 ∨ ¬v55 := by
    by_cases hpos_0 : ¬v65
    · exact Or.inl hpos_0
    · have h_lm4_0 : v65 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v70
      · exact Or.inl hpos_1
      · have h_lm4_1 : v70 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm4_2
        have u_lm4_0 : v24 := (c185.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
        have u_lm4_1 : v25 := (c186.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
        have u_lm4_2 : ¬v44 := (c124.elim (fun hl => ((hl u_lm4_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm4_1)).elim) (fun r_1 => r_1))))
        have u_lm4_3 : v27 := (c204.elim (fun hl => ((hl h_lm4_1)).elim) (fun r_0 => r_0))
        have u_lm4_4 : ¬v66 := (c190.elim id (fun r_0 => ((r_0 u_lm4_3)).elim))
        have u_lm4_5 : v51 := (c191.elim id (fun r_0 => ((u_lm4_4 r_0)).elim))
        have u_lm4_6 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm4_3)).elim))
        have u_lm4_7 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm4_3)).elim))
        have u_lm4_8 : v29 := (c205.elim (fun hl => ((hl h_lm4_1)).elim) (fun r_0 => r_0))
        have u_lm4_9 : ¬v28 := (c206.elim (fun hl => ((hl h_lm4_1)).elim) (fun r_0 => r_0))
        have u_lm4_10 : ¬v53 := (c145.elim (fun hl => ((hl u_lm4_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm4_8)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm4_9 r_2)).elim))))))
        have u_lm4_11 : ¬v68 := (c197.elim id (fun r_0 => ((u_lm4_9 r_0)).elim))
        have u_lm4_12 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm4_6 hl)).elim) (fun r_1 => (u_lm4_11 r_1)))).elim))
        have u_lm4_13 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm4_3)).elim))
        have u_lm4_14 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm4_8)).elim))
        have u_lm4_15 : ¬v73 := (c220.elim id (fun r_0 => ((u_lm4_9 r_0)).elim))
        have u_lm4_16 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm4_8)).elim))
        have u_lm4_17 : ¬v75 := (c230.elim id (fun r_0 => ((u_lm4_9 r_0)).elim))
        have u_lm4_18 : ¬v64 := (lm0.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm4_0)).elim) (fun r_1 => (r_1 h_lm4_2)))).elim))
        have u_lm4_19 : ¬v21 := (lm3.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm4_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm4_1)).elim) (fun r_2 => (r_2 h_lm4_2)))))).elim))
        have u_lm4_20 : v22 := (c14.elim (fun hl => ((u_lm4_19 hl)).elim) (fun r_0 => r_0))
        have u_lm4_21 : v62 := (c175.elim (fun hl => ((u_lm4_19 hl)).elim) (fun r_0 => r_0))
        have u_lm4_22 : v6 := (c172.elim (fun hl => ((hl u_lm4_21)).elim) (fun r_0 => r_0))
        have u_lm4_23 : v8 := (c173.elim (fun hl => ((hl u_lm4_21)).elim) (fun r_0 => r_0))
        have u_lm4_24 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm4_23)).elim) (fun r_1 => (r_1 u_lm4_20)))).elim))
        have u_lm4_25 : ¬v9 := (c47.elim (fun hl => ((hl u_lm4_23)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm4_0)).elim))))
        have u_lm4_26 : v10 := (c5.elim (fun hl => ((u_lm4_25 hl)).elim) (fun r_0 => r_0))
        exact (c48.elim (fun hl => ((hl u_lm4_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm4_26)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm4_1)).elim) (fun r_2 => (u_lm4_25 r_2)))))))
  have lm5 : ¬v24 ∨ ¬v70 ∨ ¬v76 := by
    by_cases hpos_0 : ¬v24
    · exact Or.inl hpos_0
    · have h_lm5_0 : v24 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v70
      · exact Or.inl hpos_1
      · have h_lm5_1 : v70 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm5_2
        have u_lm5_0 : v27 := (c204.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_0 => r_0))
        have u_lm5_1 : ¬v66 := (c190.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
        have u_lm5_2 : v51 := (c191.elim id (fun r_0 => ((u_lm5_1 r_0)).elim))
        have u_lm5_3 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
        have u_lm5_4 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
        have u_lm5_5 : v29 := (c205.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_0 => r_0))
        have u_lm5_6 : ¬v28 := (c206.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_0 => r_0))
        have u_lm5_7 : ¬v53 := (c145.elim (fun hl => ((hl u_lm5_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm5_6 r_2)).elim))))))
        have u_lm5_8 : ¬v68 := (c197.elim id (fun r_0 => ((u_lm5_6 r_0)).elim))
        have u_lm5_9 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_3 hl)).elim) (fun r_1 => (u_lm5_8 r_1)))).elim))
        have u_lm5_10 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
        have u_lm5_11 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm5_5)).elim))
        have u_lm5_12 : ¬v73 := (c220.elim id (fun r_0 => ((u_lm5_6 r_0)).elim))
        have u_lm5_13 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_11 hl)).elim) (fun r_2 => (u_lm5_12 r_2)))))).elim))
        have u_lm5_14 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm5_5)).elim))
        have u_lm5_15 : ¬v75 := (c230.elim id (fun r_0 => ((u_lm5_6 r_0)).elim))
        have u_lm5_16 : v30 := (c235.elim (fun hl => ((hl h_lm5_2)).elim) (fun r_0 => r_0))
        have u_lm5_17 : ¬v56 := (c152.elim (fun hl => ((hl u_lm5_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_16)).elim) (fun r_1 => r_1))))
        have u_lm5_18 : ¬v64 := (lm0.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm5_0)).elim) (fun r_1 => (r_1 u_lm5_13)))).elim))
        have u_lm5_19 : ¬v21 := (lm3.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm5_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_2 => (r_2 u_lm5_13)))))).elim))
        have u_lm5_20 : v22 := (c14.elim (fun hl => ((u_lm5_19 hl)).elim) (fun r_0 => r_0))
        have u_lm5_21 : v62 := (c175.elim (fun hl => ((u_lm5_19 hl)).elim) (fun r_0 => r_0))
        have u_lm5_22 : v6 := (c172.elim (fun hl => ((hl u_lm5_21)).elim) (fun r_0 => r_0))
        have u_lm5_23 : v8 := (c173.elim (fun hl => ((hl u_lm5_21)).elim) (fun r_0 => r_0))
        have u_lm5_24 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm5_23)).elim) (fun r_1 => (r_1 u_lm5_20)))).elim))
        have u_lm5_25 : ¬v9 := (c47.elim (fun hl => ((hl u_lm5_23)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm5_0)).elim))))
        have u_lm5_26 : v10 := (c5.elim (fun hl => ((u_lm5_25 hl)).elim) (fun r_0 => r_0))
        exact (c55.elim (fun hl => ((hl u_lm5_22)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_23)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm5_26)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm5_16)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm5_24 hl)).elim) (fun r_4 => (u_lm5_25 r_4)))))))))))
  have lm6 : ¬v62 ∨ ¬v25 ∨ ¬v29 := by
    by_cases hpos_0 : ¬v62
    · exact Or.inl hpos_0
    · have h_lm6_0 : v62 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v25
      · exact Or.inl hpos_1
      · have h_lm6_1 : v25 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm6_2
        have u_lm6_0 : v6 := (c172.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => r_0))
        have u_lm6_1 : v8 := (c173.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => r_0))
        have u_lm6_2 : ¬v7 := (c174.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => r_0))
        have u_lm6_3 : ¬v21 := (c38.elim (fun hl => ((hl u_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm6_2 r_2)).elim))))))
        have u_lm6_4 : v22 := (c14.elim (fun hl => ((u_lm6_3 hl)).elim) (fun r_0 => r_0))
        have u_lm6_5 : ¬v9 := (c54.elim (fun hl => ((hl u_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl h_lm6_2)).elim) (fun r_3 => (u_lm6_2 r_3)))).elim))))))
        have u_lm6_6 : v10 := (c5.elim (fun hl => ((u_lm6_5 hl)).elim) (fun r_0 => r_0))
        exact (c48.elim (fun hl => ((hl u_lm6_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_6)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_2 => (u_lm6_5 r_2)))))))
  have lm7 : ¬v70 ∨ ¬v76 := by
    by_cases hpos_0 : ¬v70
    · exact Or.inl hpos_0
    · have h_lm7_0 : v70 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm7_1
      have u_lm7_0 : v27 := (c204.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
      have u_lm7_1 : ¬v66 := (c190.elim id (fun r_0 => ((r_0 u_lm7_0)).elim))
      have u_lm7_2 : v51 := (c191.elim id (fun r_0 => ((u_lm7_1 r_0)).elim))
      have u_lm7_3 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm7_0)).elim))
      have u_lm7_4 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm7_0)).elim))
      have u_lm7_5 : v29 := (c205.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
      have u_lm7_6 : ¬v28 := (c206.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
      have u_lm7_7 : ¬v53 := (c145.elim (fun hl => ((hl u_lm7_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm7_6 r_2)).elim))))))
      have u_lm7_8 : ¬v68 := (c197.elim id (fun r_0 => ((u_lm7_6 r_0)).elim))
      have u_lm7_9 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm7_3 hl)).elim) (fun r_1 => (u_lm7_8 r_1)))).elim))
      have u_lm7_10 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm7_0)).elim))
      have u_lm7_11 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm7_5)).elim))
      have u_lm7_12 : ¬v73 := (c220.elim id (fun r_0 => ((u_lm7_6 r_0)).elim))
      have u_lm7_13 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm7_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm7_11 hl)).elim) (fun r_2 => (u_lm7_12 r_2)))))).elim))
      have u_lm7_14 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm7_5)).elim))
      have u_lm7_15 : ¬v75 := (c230.elim id (fun r_0 => ((u_lm7_6 r_0)).elim))
      have u_lm7_16 : v30 := (c235.elim (fun hl => ((hl h_lm7_1)).elim) (fun r_0 => r_0))
      have u_lm7_17 : ¬v56 := (c152.elim (fun hl => ((hl u_lm7_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_16)).elim) (fun r_1 => r_1))))
      have u_lm7_18 : ¬v65 := (lm4.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_1 => (r_1 u_lm7_13)))).elim))
      have u_lm7_19 : v44 := (c187.elim id (fun r_0 => ((u_lm7_18 r_0)).elim))
      have u_lm7_20 : ¬v24 := (lm5.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_1 => (r_1 h_lm7_1)))).elim))
      have u_lm7_21 : v23 := (c16.elim id (fun r_0 => ((u_lm7_20 r_0)).elim))
      have u_lm7_22 : v25 := (c17.elim (fun hl => ((u_lm7_20 hl)).elim) (fun r_0 => r_0))
      have u_lm7_23 : ¬v43 := (c123.elim (fun hl => ((hl u_lm7_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_22)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm7_20 r_2)).elim))))))
      have u_lm7_24 : ¬v61 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm7_21)).elim) (fun r_1 => (r_1 u_lm7_0)))).elim))
      have u_lm7_25 : v20 := (c171.elim id (fun r_0 => ((u_lm7_24 r_0)).elim))
      have u_lm7_26 : ¬v62 := (lm6.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm7_22)).elim) (fun r_1 => (r_1 u_lm7_5)))).elim))
      have u_lm7_27 : v21 := (c175.elim id (fun r_0 => ((u_lm7_26 r_0)).elim))
      have u_lm7_28 : ¬v36 := (c110.elim (fun hl => ((hl u_lm7_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_27)).elim) (fun r_1 => r_1))))
      have u_lm7_29 : ¬v22 := (c125.elim (fun hl => ((hl u_lm7_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_27)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm7_2)).elim))))))
      exact (c126.elim (fun hl => ((hl u_lm7_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_27)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm7_21)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm7_9)).elim) (fun r_3 => (u_lm7_29 r_3)))))))))
  have lm8 : v9 ∨ ¬v25 := by
    by_cases hpos_0 : v9
    · exact Or.inl hpos_0
    · have h_lm8_0 : ¬v9 := hpos_0
      refine Or.inr ?_
      intro h_lm8_1
      have u_lm8_0 : v8 := (c4.elim id (fun r_0 => ((h_lm8_0 r_0)).elim))
      have u_lm8_1 : v10 := (c5.elim (fun hl => ((h_lm8_0 hl)).elim) (fun r_0 => r_0))
      exact (c48.elim (fun hl => ((hl u_lm8_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm8_1)).elim) (fun r_2 => (h_lm8_0 r_2)))))))
  have lm9 : ¬v8 ∨ ¬v9 ∨ ¬v21 ∨ ¬v30 := by
    by_cases hpos_0 : ¬v8
    · exact Or.inl hpos_0
    · have h_lm9_0 : v8 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v9
      · exact Or.inl hpos_1
      · have h_lm9_1 : v9 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v21
        · exact Or.inl hpos_2
        · have h_lm9_2 : v21 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm9_3
          have u_lm9_0 : ¬v24 := (c47.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm9_1)).elim) (fun r_1 => r_1))))
          have u_lm9_1 : v23 := (c16.elim id (fun r_0 => ((u_lm9_0 r_0)).elim))
          have u_lm9_2 : v25 := (c17.elim (fun hl => ((u_lm9_0 hl)).elim) (fun r_0 => r_0))
          have u_lm9_3 : ¬v7 := (c60.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm9_1)).elim) (fun r_2 => (r_2 h_lm9_3)))))).elim))
          have u_lm9_4 : v6 := (c3.elim id (fun r_0 => ((u_lm9_3 r_0)).elim))
          exact (c38.elim (fun hl => ((hl u_lm9_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm9_2)).elim) (fun r_2 => (u_lm9_3 r_2)))))))
  have lm10 : v24 ∨ ¬v76 := by
    by_cases hpos_0 : v24
    · exact Or.inl hpos_0
    · have h_lm10_0 : ¬v24 := hpos_0
      refine Or.inr ?_
      intro h_lm10_1
      have u_lm10_0 : v23 := (c16.elim id (fun r_0 => ((h_lm10_0 r_0)).elim))
      have u_lm10_1 : v25 := (c17.elim (fun hl => ((h_lm10_0 hl)).elim) (fun r_0 => r_0))
      have u_lm10_2 : ¬v43 := (c123.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm10_0 r_2)).elim))))))
      have u_lm10_3 : ¬v65 := (c185.elim id (fun r_0 => ((h_lm10_0 r_0)).elim))
      have u_lm10_4 : v44 := (c187.elim id (fun r_0 => ((u_lm10_3 r_0)).elim))
      have u_lm10_5 : v29 := (c234.elim (fun hl => ((hl h_lm10_1)).elim) (fun r_0 => r_0))
      have u_lm10_6 : ¬v69 := (c203.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_7 : ¬v71 := (c212.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_8 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_9 : ¬v73 := (c222.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_10 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm10_8 hl)).elim) (fun r_2 => (u_lm10_9 r_2)))))).elim))
      have u_lm10_11 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_12 : ¬v75 := (c232.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_13 : v30 := (c235.elim (fun hl => ((hl h_lm10_1)).elim) (fun r_0 => r_0))
      have u_lm10_14 : ¬v56 := (c152.elim (fun hl => ((hl u_lm10_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_13)).elim) (fun r_1 => r_1))))
      have u_lm10_15 : ¬v62 := (lm6.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm10_1)).elim) (fun r_1 => (r_1 u_lm10_5)))).elim))
      have u_lm10_16 : v21 := (c175.elim id (fun r_0 => ((u_lm10_15 r_0)).elim))
      have u_lm10_17 : ¬v70 := (lm7.elim id (fun r_0 => ((r_0 h_lm10_1)).elim))
      have u_lm10_18 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_6 hl)).elim) (fun r_1 => (u_lm10_17 r_1)))).elim))
      have u_lm10_19 : v9 := (lm8.elim id (fun r_0 => ((r_0 u_lm10_1)).elim))
      have u_lm10_20 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 u_lm10_19)).elim))
      have u_lm10_21 : ¬v8 := (lm9.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm10_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_16)).elim) (fun r_2 => (r_2 u_lm10_13)))))).elim))
      have u_lm10_22 : ¬v7 := (c44.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm10_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_2 => (u_lm10_21 r_2)))))).elim))
      have u_lm10_23 : v6 := (c3.elim id (fun r_0 => ((u_lm10_22 r_0)).elim))
      have u_lm10_24 : ¬v22 := (c39.elim (fun hl => ((hl u_lm10_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_19)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((u_lm10_22 hl)).elim) (fun r_3 => (u_lm10_21 r_3)))).elim))))))
      have u_lm10_25 : ¬v39 := (c116.elim (fun hl => ((hl u_lm10_16)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm10_24 r_2)).elim))))))
      have u_lm10_26 : v57 := (c155.elim (fun hl => ((u_lm10_22 hl)).elim) (fun r_0 => r_0))
      have u_lm10_27 : v1 := (c153.elim (fun hl => ((hl u_lm10_26)).elim) (fun r_0 => r_0))
      have u_lm10_28 : v2 := (c154.elim (fun hl => ((hl u_lm10_26)).elim) (fun r_0 => r_0))
      have u_lm10_29 : ¬v3 := (c25.elim (fun hl => ((hl u_lm10_28)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm10_19)).elim))))
      have u_lm10_30 : v4 := (c1.elim (fun hl => ((u_lm10_29 hl)).elim) (fun r_0 => r_0))
      have u_lm10_31 : ¬v10 := (c26.elim (fun hl => ((hl u_lm10_28)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_30)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm10_29 r_2)).elim))))))
      have u_lm10_32 : v11 := (c6.elim (fun hl => ((u_lm10_31 hl)).elim) (fun r_0 => r_0))
      have u_lm10_33 : ¬v17 := (c31.elim (fun hl => ((hl u_lm10_27)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_28)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_30)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm10_29 r_3)).elim))))))))
      have u_lm10_34 : v16 := (c11.elim id (fun r_0 => ((u_lm10_33 r_0)).elim))
      have u_lm10_35 : v18 := (c12.elim (fun hl => ((u_lm10_33 hl)).elim) (fun r_0 => r_0))
      have u_lm10_36 : ¬v32 := (c59.elim (fun hl => ((hl u_lm10_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_32)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((u_lm10_22 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm10_21 hl)).elim) (fun r_5 => (u_lm10_31 r_5)))))).elim))))))))
      have u_lm10_37 : v31 := (c20.elim id (fun r_0 => ((u_lm10_36 r_0)).elim))
      have u_lm10_38 : ¬v15 := (c89.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm10_34)).elim) (fun r_1 => (r_1 u_lm10_5)))).elim))
      have u_lm10_39 : v14 := (c9.elim id (fun r_0 => ((u_lm10_38 r_0)).elim))
      have u_lm10_40 : ¬v28 := (c85.elim (fun hl => ((hl u_lm10_39)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_34)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm10_38 r_2)).elim))))))
      have u_lm10_41 : v27 := (c18.elim id (fun r_0 => ((u_lm10_40 r_0)).elim))
      exact (c145.elim (fun hl => ((hl u_lm10_41)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_5)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_18)).elim) (fun r_2 => (u_lm10_40 r_2)))))))
  have lm11 : ¬v25 ∨ ¬v76 := by
    by_cases hpos_0 : ¬v25
    · exact Or.inl hpos_0
    · have h_lm11_0 : v25 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm11_1
      have u_lm11_0 : v29 := (c234.elim (fun hl => ((hl h_lm11_1)).elim) (fun r_0 => r_0))
      have u_lm11_1 : ¬v69 := (c203.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_2 : ¬v71 := (c212.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_3 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_4 : ¬v73 := (c222.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_5 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_3 hl)).elim) (fun r_2 => (u_lm11_4 r_2)))))).elim))
      have u_lm11_6 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_7 : ¬v75 := (c232.elim id (fun r_0 => ((r_0 u_lm11_0)).elim))
      have u_lm11_8 : v30 := (c235.elim (fun hl => ((hl h_lm11_1)).elim) (fun r_0 => r_0))
      have u_lm11_9 : ¬v56 := (c152.elim (fun hl => ((hl u_lm11_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_8)).elim) (fun r_1 => r_1))))
      have u_lm11_10 : ¬v62 := (lm6.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm11_0)).elim) (fun r_1 => (r_1 u_lm11_0)))).elim))
      have u_lm11_11 : v21 := (c175.elim id (fun r_0 => ((u_lm11_10 r_0)).elim))
      have u_lm11_12 : ¬v70 := (lm7.elim id (fun r_0 => ((r_0 h_lm11_1)).elim))
      have u_lm11_13 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_1 hl)).elim) (fun r_1 => (u_lm11_12 r_1)))).elim))
      have u_lm11_14 : v9 := (lm8.elim id (fun r_0 => ((r_0 h_lm11_0)).elim))
      have u_lm11_15 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 u_lm11_14)).elim))
      have u_lm11_16 : ¬v8 := (lm9.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm11_14)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_11)).elim) (fun r_2 => (r_2 u_lm11_8)))))).elim))
      have u_lm11_17 : v58 := (c159.elim (fun hl => ((u_lm11_16 hl)).elim) (fun r_0 => r_0))
      have u_lm11_18 : v1 := (c156.elim (fun hl => ((hl u_lm11_17)).elim) (fun r_0 => r_0))
      have u_lm11_19 : v3 := (c157.elim (fun hl => ((hl u_lm11_17)).elim) (fun r_0 => r_0))
      have u_lm11_20 : ¬v2 := (c25.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm11_19)).elim) (fun r_1 => (r_1 u_lm11_14)))).elim))
      have u_lm11_21 : ¬v57 := (c154.elim id (fun r_0 => ((u_lm11_20 r_0)).elim))
      have u_lm11_22 : v7 := (c155.elim id (fun r_0 => ((u_lm11_21 r_0)).elim))
      have u_lm11_23 : ¬v23 := (c44.elim (fun hl => ((hl u_lm11_22)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_14)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm11_16 r_2)).elim))))))
      have u_lm11_24 : v22 := (c15.elim id (fun r_0 => ((u_lm11_23 r_0)).elim))
      have u_lm11_25 : v24 := (c16.elim (fun hl => ((u_lm11_23 hl)).elim) (fun r_0 => r_0))
      exact (c135.elim (fun hl => ((hl u_lm11_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_24)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_25)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm11_5)).elim) (fun r_3 => (u_lm11_23 r_3)))))))))
  have lm12 : ¬v9 ∨ ¬v76 := by
    by_cases hpos_0 : ¬v9
    · exact Or.inl hpos_0
    · have h_lm12_0 : v9 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm12_1
      have u_lm12_0 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 h_lm12_0)).elim))
      have u_lm12_1 : v29 := (c234.elim (fun hl => ((hl h_lm12_1)).elim) (fun r_0 => r_0))
      have u_lm12_2 : ¬v69 := (c203.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_3 : ¬v71 := (c212.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_4 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_5 : ¬v73 := (c222.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_6 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm12_4 hl)).elim) (fun r_2 => (u_lm12_5 r_2)))))).elim))
      have u_lm12_7 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_8 : ¬v75 := (c232.elim id (fun r_0 => ((r_0 u_lm12_1)).elim))
      have u_lm12_9 : v30 := (c235.elim (fun hl => ((hl h_lm12_1)).elim) (fun r_0 => r_0))
      have u_lm12_10 : ¬v56 := (c152.elim (fun hl => ((hl u_lm12_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_9)).elim) (fun r_1 => r_1))))
      have u_lm12_11 : ¬v70 := (lm7.elim id (fun r_0 => ((r_0 h_lm12_1)).elim))
      have u_lm12_12 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_2 hl)).elim) (fun r_1 => (u_lm12_11 r_1)))).elim))
      have u_lm12_13 : v24 := (lm10.elim id (fun r_0 => ((r_0 h_lm12_1)).elim))
      have u_lm12_14 : ¬v8 := (c47.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_1 => (r_1 u_lm12_13)))).elim))
      have u_lm12_15 : v58 := (c159.elim (fun hl => ((u_lm12_14 hl)).elim) (fun r_0 => r_0))
      have u_lm12_16 : v1 := (c156.elim (fun hl => ((hl u_lm12_15)).elim) (fun r_0 => r_0))
      have u_lm12_17 : v3 := (c157.elim (fun hl => ((hl u_lm12_15)).elim) (fun r_0 => r_0))
      have u_lm12_18 : ¬v2 := (c25.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm12_17)).elim) (fun r_1 => (r_1 h_lm12_0)))).elim))
      have u_lm12_19 : ¬v57 := (c154.elim id (fun r_0 => ((u_lm12_18 r_0)).elim))
      have u_lm12_20 : v7 := (c155.elim id (fun r_0 => ((u_lm12_19 r_0)).elim))
      have u_lm12_21 : ¬v23 := (c44.elim (fun hl => ((hl u_lm12_20)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm12_14 r_2)).elim))))))
      have u_lm12_22 : v22 := (c15.elim id (fun r_0 => ((u_lm12_21 r_0)).elim))
      have u_lm12_23 : ¬v41 := (c120.elim (fun hl => ((hl u_lm12_22)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_13)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm12_21 r_2)).elim))))))
      have u_lm12_24 : ¬v21 := (c135.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm12_22)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm12_13)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm12_6)).elim) (fun r_3 => (u_lm12_21 r_3)))))))).elim))
      have u_lm12_25 : ¬v59 := (c163.elim id (fun r_0 => ((r_0 u_lm12_17)).elim))
      have u_lm12_26 : ¬v60 := (c165.elim id (fun r_0 => ((u_lm12_18 r_0)).elim))
      have u_lm12_27 : v10 := (c168.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_25 hl)).elim) (fun r_1 => (u_lm12_26 r_1)))).elim))
      have u_lm12_28 : ¬v32 := (c63.elim (fun hl => ((hl u_lm12_20)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm12_27)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm12_14 r_3)).elim))))))))
      have u_lm12_29 : v31 := (c20.elim id (fun r_0 => ((u_lm12_28 r_0)).elim))
      have u_lm12_30 : ¬v62 := (c173.elim id (fun r_0 => ((u_lm12_14 r_0)).elim))
      exact (c175.elim (fun hl => ((u_lm12_24 hl)).elim) (fun r_0 => (u_lm12_30 r_0)))
  have lm13 : v7 ∨ ¬v76 := by
    by_cases hpos_0 : v7
    · exact Or.inl hpos_0
    · have h_lm13_0 : ¬v7 := hpos_0
      refine Or.inr ?_
      intro h_lm13_1
      have u_lm13_0 : v6 := (c3.elim id (fun r_0 => ((h_lm13_0 r_0)).elim))
      have u_lm13_1 : v57 := (c155.elim (fun hl => ((h_lm13_0 hl)).elim) (fun r_0 => r_0))
      have u_lm13_2 : v1 := (c153.elim (fun hl => ((hl u_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_3 : v2 := (c154.elim (fun hl => ((hl u_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_4 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 u_lm13_3)).elim))
      have u_lm13_5 : v8 := (c159.elim id (fun r_0 => ((u_lm13_4 r_0)).elim))
      have u_lm13_6 : ¬v21 := (c38.elim (fun hl => ((hl u_lm13_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm13_0 r_2)).elim))))))
      have u_lm13_7 : v22 := (c14.elim (fun hl => ((u_lm13_6 hl)).elim) (fun r_0 => r_0))
      have u_lm13_8 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 u_lm13_3)).elim))
      have u_lm13_9 : ¬v61 := (c170.elim id (fun r_0 => ((h_lm13_0 r_0)).elim))
      have u_lm13_10 : v20 := (c171.elim id (fun r_0 => ((u_lm13_9 r_0)).elim))
      have u_lm13_11 : ¬v37 := (c111.elim (fun hl => ((hl u_lm13_10)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_7)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm13_6 r_2)).elim))))))
      have u_lm13_12 : v62 := (c175.elim (fun hl => ((u_lm13_6 hl)).elim) (fun r_0 => r_0))
      have u_lm13_13 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm13_5)).elim))
      have u_lm13_14 : ¬v64 := (c181.elim id (fun r_0 => ((h_lm13_0 r_0)).elim))
      have u_lm13_15 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm13_13 hl)).elim) (fun r_1 => (u_lm13_14 r_1)))).elim))
      have u_lm13_16 : ¬v40 := (c119.elim (fun hl => ((hl u_lm13_7)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_15)).elim) (fun r_1 => r_1))))
      have u_lm13_17 : ¬v53 := (c129.elim (fun hl => ((hl u_lm13_10)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_7)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm13_15)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm13_6 r_3)).elim))))))))
      have u_lm13_18 : v29 := (c234.elim (fun hl => ((hl h_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_19 : ¬v9 := (c54.elim (fun hl => ((hl u_lm13_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm13_18)).elim) (fun r_3 => (h_lm13_0 r_3)))).elim))))))
      have u_lm13_20 : v10 := (c5.elim (fun hl => ((u_lm13_19 hl)).elim) (fun r_0 => r_0))
      have u_lm13_21 : ¬v25 := (c48.elim (fun hl => ((hl u_lm13_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_20)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm13_19 r_2)).elim))))))
      have u_lm13_22 : v24 := (c17.elim id (fun r_0 => ((u_lm13_21 r_0)).elim))
      have u_lm13_23 : ¬v30 := (c55.elim (fun hl => ((hl u_lm13_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_5)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm13_20)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((h_lm13_0 hl)).elim) (fun r_4 => (u_lm13_19 r_4)))).elim))))))))
      exact (c235.elim (fun hl => ((hl h_lm13_1)).elim) (fun r_0 => (u_lm13_23 r_0)))
  have lm14 : ¬v58 ∨ ¬v8 := by
    by_cases hpos_0 : ¬v58
    · exact Or.inl hpos_0
    · have h_lm14_0 : v58 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm14_1
      have u_lm14_0 : v1 := (c156.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
      have u_lm14_1 : v3 := (c157.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
      have u_lm14_2 : v2 := (c22.elim (fun hl => ((hl u_lm14_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm14_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm14_1)).elim) (fun r_2 => r_2))))))
      exact (c158.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => (r_0 u_lm14_2)))
  have lm15 : ¬v16 ∨ ¬v28 ∨ ¬v29 := by
    by_cases hpos_0 : ¬v16
    · exact Or.inl hpos_0
    · have h_lm15_0 : v16 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v28
      · exact Or.inl hpos_1
      · have h_lm15_1 : v28 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm15_2
        have u_lm15_0 : ¬v15 := (c89.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_1 => (r_1 h_lm15_2)))).elim))
        have u_lm15_1 : v14 := (c9.elim id (fun r_0 => ((u_lm15_0 r_0)).elim))
        exact (c85.elim (fun hl => ((hl u_lm15_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm15_1)).elim) (fun r_2 => (u_lm15_0 r_2)))))))
  have lm16 : v16 ∨ ¬v15 ∨ ¬v30 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm16_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v15
      · exact Or.inl hpos_1
      · have h_lm16_1 : v15 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm16_2
        have u_lm16_0 : v17 := (c11.elim (fun hl => ((h_lm16_0 hl)).elim) (fun r_0 => r_0))
        exact (c90.elim (fun hl => ((hl h_lm16_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm16_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm16_2)).elim) (fun r_2 => (h_lm16_0 r_2)))))))
  have lm17 : v16 ∨ ¬v30 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm17_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      intro h_lm17_1
      have u_lm17_0 : v15 := (c10.elim id (fun r_0 => ((h_lm17_0 r_0)).elim))
      exact (lm16.elim (fun hl => ((h_lm17_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm17_0)).elim) (fun r_1 => (r_1 h_lm17_1)))))
  have lm18 : ¬v76 := by
    intro h_lm18_0
    have u_lm18_0 : v29 := (c234.elim (fun hl => ((hl h_lm18_0)).elim) (fun r_0 => r_0))
    have u_lm18_1 : ¬v69 := (c203.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_2 : ¬v71 := (c212.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_3 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_4 : ¬v73 := (c222.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_5 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_3 hl)).elim) (fun r_2 => (u_lm18_4 r_2)))))).elim))
    have u_lm18_6 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_7 : ¬v75 := (c232.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
    have u_lm18_8 : v30 := (c235.elim (fun hl => ((hl h_lm18_0)).elim) (fun r_0 => r_0))
    have u_lm18_9 : ¬v56 := (c152.elim (fun hl => ((hl u_lm18_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_8)).elim) (fun r_1 => r_1))))
    have u_lm18_10 : ¬v70 := (lm7.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
    have u_lm18_11 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_1 hl)).elim) (fun r_1 => (u_lm18_10 r_1)))).elim))
    have u_lm18_12 : v24 := (lm10.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
    have u_lm18_13 : ¬v64 := (lm0.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm18_12)).elim) (fun r_1 => (r_1 u_lm18_5)))).elim))
    have u_lm18_14 : ¬v25 := (lm11.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
    have u_lm18_15 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm18_14 r_0)).elim))
    have u_lm18_16 : v44 := (c187.elim id (fun r_0 => ((u_lm18_15 r_0)).elim))
    have u_lm18_17 : ¬v9 := (lm12.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
    have u_lm18_18 : v8 := (c4.elim id (fun r_0 => ((u_lm18_17 r_0)).elim))
    have u_lm18_19 : v10 := (c5.elim (fun hl => ((u_lm18_17 hl)).elim) (fun r_0 => r_0))
    have u_lm18_20 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm18_18)).elim))
    have u_lm18_21 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_20 hl)).elim) (fun r_1 => (u_lm18_13 r_1)))).elim))
    have u_lm18_22 : ¬v42 := (c122.elim (fun hl => ((hl u_lm18_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_12)).elim) (fun r_1 => r_1))))
    have u_lm18_23 : v7 := (lm13.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
    have u_lm18_24 : ¬v22 := (c43.elim (fun hl => ((hl u_lm18_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_18)).elim) (fun r_1 => r_1))))
    have u_lm18_25 : v21 := (c14.elim id (fun r_0 => ((u_lm18_24 r_0)).elim))
    have u_lm18_26 : ¬v31 := (c61.elim (fun hl => ((hl u_lm18_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_18)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm18_19)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm18_17 r_3)).elim))))))))
    have u_lm18_27 : v32 := (c20.elim (fun hl => ((u_lm18_26 hl)).elim) (fun r_0 => r_0))
    have u_lm18_28 : ¬v39 := (c116.elim (fun hl => ((hl u_lm18_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_21)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm18_24 r_2)).elim))))))
    have u_lm18_29 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 u_lm18_23)).elim))
    have u_lm18_30 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 u_lm18_18)).elim))
    have u_lm18_31 : v16 := (lm17.elim id (fun r_0 => ((r_0 u_lm18_8)).elim))
    have u_lm18_32 : ¬v15 := (c89.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm18_31)).elim) (fun r_1 => (r_1 u_lm18_0)))).elim))
    have u_lm18_33 : v14 := (c9.elim id (fun r_0 => ((u_lm18_32 r_0)).elim))
    have u_lm18_34 : ¬v28 := (c85.elim (fun hl => ((hl u_lm18_33)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_31)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm18_32 r_2)).elim))))))
    have u_lm18_35 : v27 := (c18.elim id (fun r_0 => ((u_lm18_34 r_0)).elim))
    exact (c145.elim (fun hl => ((hl u_lm18_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm18_11)).elim) (fun r_2 => (u_lm18_34 r_2)))))))
  have lm19 : v9 ∨ ¬v31 ∨ ¬v16 := by
    by_cases hpos_0 : v9
    · exact Or.inl hpos_0
    · have h_lm19_0 : ¬v9 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v31
      · exact Or.inl hpos_1
      · have h_lm19_1 : v31 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm19_2
        have u_lm19_0 : v8 := (c4.elim id (fun r_0 => ((h_lm19_0 r_0)).elim))
        have u_lm19_1 : v10 := (c5.elim (fun hl => ((h_lm19_0 hl)).elim) (fun r_0 => r_0))
        have u_lm19_2 : ¬v25 := (c48.elim (fun hl => ((hl u_lm19_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm19_0 r_2)).elim))))))
        have u_lm19_3 : v24 := (c17.elim id (fun r_0 => ((u_lm19_2 r_0)).elim))
        have u_lm19_4 : ¬v7 := (c61.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm19_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm19_1)).elim) (fun r_3 => (h_lm19_0 r_3)))))))).elim))
        have u_lm19_5 : v6 := (c3.elim id (fun r_0 => ((u_lm19_4 r_0)).elim))
        have u_lm19_6 : ¬v21 := (c38.elim (fun hl => ((hl u_lm19_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm19_4 r_2)).elim))))))
        have u_lm19_7 : v22 := (c14.elim (fun hl => ((u_lm19_6 hl)).elim) (fun r_0 => r_0))
        have u_lm19_8 : ¬v30 := (c55.elim (fun hl => ((hl u_lm19_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_1)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((u_lm19_4 hl)).elim) (fun r_4 => (h_lm19_0 r_4)))).elim))))))))
        have u_lm19_9 : ¬v17 := (c93.elim (fun hl => ((hl h_lm19_2)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm19_1)).elim))))
        have u_lm19_10 : v18 := (c12.elim (fun hl => ((u_lm19_9 hl)).elim) (fun r_0 => r_0))
        have u_lm19_11 : ¬v32 := (c94.elim (fun hl => ((hl h_lm19_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_10)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm19_9 r_2)).elim))))))
        have u_lm19_12 : v57 := (c155.elim (fun hl => ((u_lm19_4 hl)).elim) (fun r_0 => r_0))
        have u_lm19_13 : v1 := (c153.elim (fun hl => ((hl u_lm19_12)).elim) (fun r_0 => r_0))
        have u_lm19_14 : v2 := (c154.elim (fun hl => ((hl u_lm19_12)).elim) (fun r_0 => r_0))
        have u_lm19_15 : ¬v3 := (c30.elim (fun hl => ((hl u_lm19_13)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_14)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 h_lm19_2)).elim))))))
        have u_lm19_16 : v4 := (c1.elim (fun hl => ((u_lm19_15 hl)).elim) (fun r_0 => r_0))
        exact (c26.elim (fun hl => ((hl u_lm19_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_16)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_1)).elim) (fun r_2 => (u_lm19_15 r_2)))))))
  have lm20 : ¬v8 ∨ ¬v9 ∨ v28 := by
    by_cases hpos_0 : ¬v8
    · exact Or.inl hpos_0
    · have h_lm20_0 : v8 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v9
      · exact Or.inl hpos_1
      · have h_lm20_1 : v9 := not_not.mp hpos_1
        refine Or.inr ?_
        by_contra h_lm20_2
        have u_lm20_0 : v27 := (c18.elim id (fun r_0 => ((h_lm20_2 r_0)).elim))
        have u_lm20_1 : v29 := (c19.elim (fun hl => ((h_lm20_2 hl)).elim) (fun r_0 => r_0))
        have u_lm20_2 : ¬v24 := (c47.elim (fun hl => ((hl h_lm20_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm20_1)).elim) (fun r_1 => r_1))))
        have u_lm20_3 : v23 := (c16.elim id (fun r_0 => ((u_lm20_2 r_0)).elim))
        have u_lm20_4 : v25 := (c17.elim (fun hl => ((u_lm20_2 hl)).elim) (fun r_0 => r_0))
        have u_lm20_5 : ¬v43 := (c123.elim (fun hl => ((hl u_lm20_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_4)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm20_2 r_2)).elim))))))
        have u_lm20_6 : ¬v53 := (c145.elim (fun hl => ((hl u_lm20_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm20_2 r_2)).elim))))))
        have u_lm20_7 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 h_lm20_0)).elim))
        have u_lm20_8 : ¬v64 := (c183.elim id (fun r_0 => ((r_0 h_lm20_0)).elim))
        have u_lm20_9 : ¬v65 := (c185.elim id (fun r_0 => ((u_lm20_2 r_0)).elim))
        have u_lm20_10 : v44 := (c187.elim id (fun r_0 => ((u_lm20_9 r_0)).elim))
        have u_lm20_11 : ¬v66 := (c189.elim id (fun r_0 => ((h_lm20_2 r_0)).elim))
        have u_lm20_12 : v51 := (c191.elim id (fun r_0 => ((u_lm20_11 r_0)).elim))
        have u_lm20_13 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
        have u_lm20_14 : ¬v68 := (c197.elim id (fun r_0 => ((h_lm20_2 r_0)).elim))
        have u_lm20_15 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_13 hl)).elim) (fun r_1 => (u_lm20_14 r_1)))).elim))
        have u_lm20_16 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
        have u_lm20_17 : v70 := (c207.elim (fun hl => ((u_lm20_6 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm20_16 hl)).elim) (fun r_1 => r_1))))
        have u_lm20_18 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
        have u_lm20_19 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm20_1)).elim))
        have u_lm20_20 : ¬v73 := (c220.elim id (fun r_0 => ((h_lm20_2 r_0)).elim))
        have u_lm20_21 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_18 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_19 hl)).elim) (fun r_2 => (u_lm20_20 r_2)))))).elim))
        have u_lm20_22 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm20_1)).elim))
        have u_lm20_23 : ¬v75 := (c230.elim id (fun r_0 => ((h_lm20_2 r_0)).elim))
        have u_lm20_24 : ¬v61 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm20_3)).elim) (fun r_1 => (r_1 u_lm20_0)))).elim))
        have u_lm20_25 : v20 := (c171.elim id (fun r_0 => ((u_lm20_24 r_0)).elim))
        have u_lm20_26 : ¬v62 := (lm6.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm20_4)).elim) (fun r_1 => (r_1 u_lm20_1)))).elim))
        have u_lm20_27 : v21 := (c175.elim id (fun r_0 => ((u_lm20_26 r_0)).elim))
        have u_lm20_28 : ¬v36 := (c110.elim (fun hl => ((hl u_lm20_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_27)).elim) (fun r_1 => r_1))))
        have u_lm20_29 : ¬v22 := (c125.elim (fun hl => ((hl u_lm20_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_27)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm20_12)).elim))))))
        exact (c126.elim (fun hl => ((hl u_lm20_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_27)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm20_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm20_15)).elim) (fun r_3 => (u_lm20_29 r_3)))))))))
  have lm21 : ¬v9 ∨ v28 := by
    by_cases hpos_0 : ¬v9
    · exact Or.inl hpos_0
    · have h_lm21_0 : v9 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm21_1
      have u_lm21_0 : v27 := (c18.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
      have u_lm21_1 : v29 := (c19.elim (fun hl => ((h_lm21_1 hl)).elim) (fun r_0 => r_0))
      have u_lm21_2 : ¬v53 := (c145.elim (fun hl => ((hl u_lm21_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm21_1 r_2)).elim))))))
      have u_lm21_3 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 h_lm21_0)).elim))
      have u_lm21_4 : ¬v66 := (c189.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
      have u_lm21_5 : v51 := (c191.elim id (fun r_0 => ((u_lm21_4 r_0)).elim))
      have u_lm21_6 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm21_0)).elim))
      have u_lm21_7 : ¬v68 := (c197.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
      have u_lm21_8 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_6 hl)).elim) (fun r_1 => (u_lm21_7 r_1)))).elim))
      have u_lm21_9 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm21_0)).elim))
      have u_lm21_10 : v70 := (c207.elim (fun hl => ((u_lm21_2 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm21_9 hl)).elim) (fun r_1 => r_1))))
      have u_lm21_11 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm21_0)).elim))
      have u_lm21_12 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm21_1)).elim))
      have u_lm21_13 : ¬v73 := (c220.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
      have u_lm21_14 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_11 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_12 hl)).elim) (fun r_2 => (u_lm21_13 r_2)))))).elim))
      have u_lm21_15 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm21_1)).elim))
      have u_lm21_16 : ¬v75 := (c230.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
      have u_lm21_17 : ¬v65 := (lm4.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm21_10)).elim) (fun r_1 => (r_1 u_lm21_14)))).elim))
      have u_lm21_18 : v44 := (c187.elim id (fun r_0 => ((u_lm21_17 r_0)).elim))
      have u_lm21_19 : ¬v76 := (lm7.elim (fun hl => ((hl u_lm21_10)).elim) (fun r_0 => r_0))
      have u_lm21_20 : v56 := (c236.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_15 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_16 hl)).elim) (fun r_2 => (u_lm21_19 r_2)))))).elim))
      have u_lm21_21 : ¬v30 := (c152.elim (fun hl => ((hl u_lm21_1)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm21_20)).elim))))
      have u_lm21_22 : ¬v8 := (lm20.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm21_0)).elim) (fun r_1 => (h_lm21_1 r_1)))).elim))
      have u_lm21_23 : v58 := (c159.elim (fun hl => ((u_lm21_22 hl)).elim) (fun r_0 => r_0))
      have u_lm21_24 : v1 := (c156.elim (fun hl => ((hl u_lm21_23)).elim) (fun r_0 => r_0))
      have u_lm21_25 : v3 := (c157.elim (fun hl => ((hl u_lm21_23)).elim) (fun r_0 => r_0))
      have u_lm21_26 : ¬v2 := (c25.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm21_25)).elim) (fun r_1 => (r_1 h_lm21_0)))).elim))
      have u_lm21_27 : ¬v57 := (c154.elim id (fun r_0 => ((u_lm21_26 r_0)).elim))
      have u_lm21_28 : v7 := (c155.elim id (fun r_0 => ((u_lm21_27 r_0)).elim))
      have u_lm21_29 : ¬v23 := (c44.elim (fun hl => ((hl u_lm21_28)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm21_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm21_22 r_2)).elim))))))
      have u_lm21_30 : v22 := (c15.elim id (fun r_0 => ((u_lm21_29 r_0)).elim))
      have u_lm21_31 : v24 := (c16.elim (fun hl => ((u_lm21_29 hl)).elim) (fun r_0 => r_0))
      have u_lm21_32 : ¬v41 := (c120.elim (fun hl => ((hl u_lm21_30)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_31)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm21_29 r_2)).elim))))))
      have u_lm21_33 : ¬v25 := (c124.elim (fun hl => ((hl u_lm21_31)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm21_18)).elim))))
      have u_lm21_34 : ¬v21 := (c135.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm21_30)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm21_31)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm21_14)).elim) (fun r_3 => (u_lm21_29 r_3)))))))).elim))
      have u_lm21_35 : ¬v59 := (c163.elim id (fun r_0 => ((r_0 u_lm21_25)).elim))
      have u_lm21_36 : ¬v60 := (c165.elim id (fun r_0 => ((u_lm21_26 r_0)).elim))
      have u_lm21_37 : v10 := (c168.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_35 hl)).elim) (fun r_1 => (u_lm21_36 r_1)))).elim))
      have u_lm21_38 : ¬v32 := (c63.elim (fun hl => ((hl u_lm21_28)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm21_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm21_37)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm21_22 r_3)).elim))))))))
      have u_lm21_39 : v31 := (c20.elim id (fun r_0 => ((u_lm21_38 r_0)).elim))
      have u_lm21_40 : ¬v62 := (c173.elim id (fun r_0 => ((u_lm21_22 r_0)).elim))
      exact (c175.elim (fun hl => ((u_lm21_34 hl)).elim) (fun r_0 => (u_lm21_40 r_0)))
  have lm22 : v28 ∨ ¬v16 := by
    by_cases hpos_0 : v28
    · exact Or.inl hpos_0
    · have h_lm22_0 : ¬v28 := hpos_0
      refine Or.inr ?_
      intro h_lm22_1
      have u_lm22_0 : v27 := (c18.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_1 : v29 := (c19.elim (fun hl => ((h_lm22_0 hl)).elim) (fun r_0 => r_0))
      have u_lm22_2 : ¬v15 := (c89.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm22_1)).elim) (fun r_1 => (r_1 u_lm22_1)))).elim))
      have u_lm22_3 : v14 := (c9.elim id (fun r_0 => ((u_lm22_2 r_0)).elim))
      have u_lm22_4 : ¬v53 := (c145.elim (fun hl => ((hl u_lm22_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm22_0 r_2)).elim))))))
      have u_lm22_5 : ¬v66 := (c189.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_6 : v51 := (c191.elim id (fun r_0 => ((u_lm22_5 r_0)).elim))
      have u_lm22_7 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm22_0)).elim))
      have u_lm22_8 : ¬v68 := (c197.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_9 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_7 hl)).elim) (fun r_1 => (u_lm22_8 r_1)))).elim))
      have u_lm22_10 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm22_0)).elim))
      have u_lm22_11 : v70 := (c207.elim (fun hl => ((u_lm22_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm22_10 hl)).elim) (fun r_1 => r_1))))
      have u_lm22_12 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm22_0)).elim))
      have u_lm22_13 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm22_1)).elim))
      have u_lm22_14 : ¬v73 := (c220.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_15 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm22_13 hl)).elim) (fun r_2 => (u_lm22_14 r_2)))))).elim))
      have u_lm22_16 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm22_1)).elim))
      have u_lm22_17 : ¬v75 := (c230.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_18 : ¬v65 := (lm4.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_1 => (r_1 u_lm22_15)))).elim))
      have u_lm22_19 : v44 := (c187.elim id (fun r_0 => ((u_lm22_18 r_0)).elim))
      have u_lm22_20 : ¬v76 := (lm7.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_0 => r_0))
      have u_lm22_21 : v56 := (c236.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm22_17 hl)).elim) (fun r_2 => (u_lm22_20 r_2)))))).elim))
      have u_lm22_22 : ¬v30 := (c152.elim (fun hl => ((hl u_lm22_1)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm22_21)).elim))))
      have u_lm22_23 : ¬v9 := (lm21.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_24 : v8 := (c4.elim id (fun r_0 => ((u_lm22_23 r_0)).elim))
      have u_lm22_25 : v10 := (c5.elim (fun hl => ((u_lm22_23 hl)).elim) (fun r_0 => r_0))
      have u_lm22_26 : ¬v25 := (c48.elim (fun hl => ((hl u_lm22_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_25)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm22_23 r_2)).elim))))))
      have u_lm22_27 : v24 := (c17.elim id (fun r_0 => ((u_lm22_26 r_0)).elim))
      have u_lm22_28 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm22_24)).elim))
      have u_lm22_29 : ¬v64 := (c182.elim id (fun r_0 => ((u_lm22_23 r_0)).elim))
      have u_lm22_30 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_28 hl)).elim) (fun r_1 => (u_lm22_29 r_1)))).elim))
      have u_lm22_31 : ¬v42 := (c122.elim (fun hl => ((hl u_lm22_30)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_27)).elim) (fun r_1 => r_1))))
      have u_lm22_32 : ¬v61 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm22_30)).elim) (fun r_1 => (r_1 u_lm22_0)))).elim))
      have u_lm22_33 : v20 := (c171.elim id (fun r_0 => ((u_lm22_32 r_0)).elim))
      have u_lm22_34 : ¬v21 := (lm3.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm22_27)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_2 => (r_2 u_lm22_15)))))).elim))
      have u_lm22_35 : v22 := (c14.elim (fun hl => ((u_lm22_34 hl)).elim) (fun r_0 => r_0))
      have u_lm22_36 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm22_24)).elim) (fun r_1 => (r_1 u_lm22_35)))).elim))
      have u_lm22_37 : v6 := (c3.elim id (fun r_0 => ((u_lm22_36 r_0)).elim))
      have u_lm22_38 : ¬v11 := (c76.elim (fun hl => ((hl u_lm22_37)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_24)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm22_25)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm22_19)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm22_36 hl)).elim) (fun r_5 => (u_lm22_23 r_5)))))).elim))))))))
      have u_lm22_39 : v12 := (c7.elim (fun hl => ((u_lm22_38 hl)).elim) (fun r_0 => r_0))
      have u_lm22_40 : ¬v37 := (c111.elim (fun hl => ((hl u_lm22_33)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_35)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm22_34 r_2)).elim))))))
      have u_lm22_41 : ¬v40 := (c119.elim (fun hl => ((hl u_lm22_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_30)).elim) (fun r_1 => r_1))))
      have u_lm22_42 : v57 := (c155.elim (fun hl => ((u_lm22_36 hl)).elim) (fun r_0 => r_0))
      have u_lm22_43 : v1 := (c153.elim (fun hl => ((hl u_lm22_42)).elim) (fun r_0 => r_0))
      have u_lm22_44 : v2 := (c154.elim (fun hl => ((hl u_lm22_42)).elim) (fun r_0 => r_0))
      have u_lm22_45 : ¬v3 := (c30.elim (fun hl => ((hl u_lm22_43)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_44)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 h_lm22_1)).elim))))))
      have u_lm22_46 : v4 := (c1.elim (fun hl => ((u_lm22_45 hl)).elim) (fun r_0 => r_0))
      exact (c26.elim (fun hl => ((hl u_lm22_44)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_46)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm22_25)).elim) (fun r_2 => (u_lm22_45 r_2)))))))
  have lm23 : v15 ∨ ¬v16 := by
    by_cases hpos_0 : v15
    · exact Or.inl hpos_0
    · have h_lm23_0 : ¬v15 := hpos_0
      refine Or.inr ?_
      intro h_lm23_1
      have u_lm23_0 : v14 := (c9.elim id (fun r_0 => ((h_lm23_0 r_0)).elim))
      have u_lm23_1 : ¬v28 := (c85.elim (fun hl => ((hl u_lm23_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm23_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm23_0 r_2)).elim))))))
      exact (lm22.elim (fun hl => ((u_lm23_1 hl)).elim) (fun r_0 => (r_0 h_lm23_1)))
  have lm24 : v21 ∨ v9 ∨ ¬v53 := by
    by_cases hpos_0 : v21
    · exact Or.inl hpos_0
    · have h_lm24_0 : ¬v21 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v9
      · exact Or.inl hpos_1
      · have h_lm24_1 : ¬v9 := hpos_1
        refine Or.inr ?_
        intro h_lm24_2
        have u_lm24_0 : v8 := (c4.elim id (fun r_0 => ((h_lm24_1 r_0)).elim))
        have u_lm24_1 : v10 := (c5.elim (fun hl => ((h_lm24_1 hl)).elim) (fun r_0 => r_0))
        have u_lm24_2 : v22 := (c14.elim (fun hl => ((h_lm24_0 hl)).elim) (fun r_0 => r_0))
        have u_lm24_3 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm24_0)).elim) (fun r_1 => (r_1 u_lm24_2)))).elim))
        have u_lm24_4 : v6 := (c3.elim id (fun r_0 => ((u_lm24_3 r_0)).elim))
        have u_lm24_5 : ¬v25 := (c48.elim (fun hl => ((hl u_lm24_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm24_1 r_2)).elim))))))
        have u_lm24_6 : v24 := (c17.elim id (fun r_0 => ((u_lm24_5 r_0)).elim))
        have u_lm24_7 : ¬v30 := (c55.elim (fun hl => ((hl u_lm24_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm24_1)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((u_lm24_3 hl)).elim) (fun r_4 => (h_lm24_1 r_4)))).elim))))))))
        have u_lm24_8 : v57 := (c155.elim (fun hl => ((u_lm24_3 hl)).elim) (fun r_0 => r_0))
        have u_lm24_9 : v1 := (c153.elim (fun hl => ((hl u_lm24_8)).elim) (fun r_0 => r_0))
        have u_lm24_10 : v2 := (c154.elim (fun hl => ((hl u_lm24_8)).elim) (fun r_0 => r_0))
        have u_lm24_11 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 u_lm24_10)).elim))
        have u_lm24_12 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 u_lm24_10)).elim))
        have u_lm24_13 : ¬v61 := (c170.elim id (fun r_0 => ((u_lm24_3 r_0)).elim))
        have u_lm24_14 : v20 := (c171.elim id (fun r_0 => ((u_lm24_13 r_0)).elim))
        have u_lm24_15 : ¬v37 := (c111.elim (fun hl => ((hl u_lm24_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_2)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm24_0 r_2)).elim))))))
        have u_lm24_16 : ¬v23 := (c129.elim (fun hl => ((hl u_lm24_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_2)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl h_lm24_2)).elim) (fun r_3 => (h_lm24_0 r_3)))).elim))))))
        have u_lm24_17 : ¬v41 := (c120.elim (fun hl => ((hl u_lm24_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_6)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm24_16 r_2)).elim))))))
        have u_lm24_18 : ¬v54 := (c130.elim (fun hl => ((hl u_lm24_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm24_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm24_6)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((h_lm24_0 hl)).elim) (fun r_4 => (u_lm24_16 r_4)))).elim))))))))
        have u_lm24_19 : v62 := (c175.elim (fun hl => ((h_lm24_0 hl)).elim) (fun r_0 => r_0))
        have u_lm24_20 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm24_0)).elim))
        have u_lm24_21 : ¬v64 := (c181.elim id (fun r_0 => ((u_lm24_3 r_0)).elim))
        exact (c184.elim (fun hl => ((u_lm24_16 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm24_20 hl)).elim) (fun r_1 => (u_lm24_21 r_1)))))
  have lm25 : v9 ∨ ¬v16 := by
    by_cases hpos_0 : v9
    · exact Or.inl hpos_0
    · have h_lm25_0 : ¬v9 := hpos_0
      refine Or.inr ?_
      intro h_lm25_1
      have u_lm25_0 : v8 := (c4.elim id (fun r_0 => ((h_lm25_0 r_0)).elim))
      have u_lm25_1 : v10 := (c5.elim (fun hl => ((h_lm25_0 hl)).elim) (fun r_0 => r_0))
      have u_lm25_2 : ¬v25 := (c48.elim (fun hl => ((hl u_lm25_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm25_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm25_0 r_2)).elim))))))
      have u_lm25_3 : v24 := (c17.elim id (fun r_0 => ((u_lm25_2 r_0)).elim))
      have u_lm25_4 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm25_0)).elim))
      have u_lm25_5 : ¬v64 := (c182.elim id (fun r_0 => ((h_lm25_0 r_0)).elim))
      have u_lm25_6 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm25_4 hl)).elim) (fun r_1 => (u_lm25_5 r_1)))).elim))
      have u_lm25_7 : ¬v42 := (c122.elim (fun hl => ((hl u_lm25_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm25_3)).elim) (fun r_1 => r_1))))
      have u_lm25_8 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm25_2 r_0)).elim))
      have u_lm25_9 : v44 := (c187.elim id (fun r_0 => ((u_lm25_8 r_0)).elim))
      have u_lm25_10 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 u_lm25_0)).elim))
      have u_lm25_11 : ¬v76 := lm18
      have u_lm25_12 : ¬v31 := (lm19.elim (fun hl => ((h_lm25_0 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm25_1)).elim))))
      have u_lm25_13 : v32 := (c20.elim (fun hl => ((u_lm25_12 hl)).elim) (fun r_0 => r_0))
      have u_lm25_14 : ¬v72 := (c216.elim id (fun r_0 => ((u_lm25_12 r_0)).elim))
      have u_lm25_15 : ¬v75 := (c231.elim id (fun r_0 => ((u_lm25_12 r_0)).elim))
      have u_lm25_16 : v28 := (lm22.elim id (fun r_0 => ((r_0 h_lm25_1)).elim))
      have u_lm25_17 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm25_16)).elim))
      have u_lm25_18 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm25_16)).elim))
      have u_lm25_19 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm25_16)).elim))
      have u_lm25_20 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm25_18 hl)).elim) (fun r_1 => (u_lm25_19 r_1)))).elim))
      have u_lm25_21 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm25_16)).elim))
      have u_lm25_22 : ¬v74 := (c226.elim id (fun r_0 => ((r_0 u_lm25_16)).elim))
      have u_lm25_23 : v56 := (c236.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm25_22 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm25_15 hl)).elim) (fun r_2 => (u_lm25_11 r_2)))))).elim))
      have u_lm25_24 : ¬v29 := (lm15.elim (fun hl => ((hl h_lm25_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm25_16)).elim) (fun r_1 => r_1))))
      have u_lm25_25 : v15 := (lm23.elim id (fun r_0 => ((r_0 h_lm25_1)).elim))
      have u_lm25_26 : v21 := (lm24.elim id (fun r_0 => ((r_0.elim (fun hl => ((h_lm25_0 hl)).elim) (fun r_1 => (r_1 u_lm25_20)))).elim))
      have u_lm25_27 : v22 := (c137.elim (fun hl => ((hl u_lm25_26)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm25_6)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm25_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm25_23)).elim) (fun r_3 => r_3))))))))
      have u_lm25_28 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm25_0)).elim) (fun r_1 => (r_1 u_lm25_27)))).elim))
      have u_lm25_29 : v6 := (c3.elim id (fun r_0 => ((u_lm25_28 r_0)).elim))
      exact (c38.elim (fun hl => ((hl u_lm25_29)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm25_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm25_26)).elim) (fun r_2 => (u_lm25_28 r_2)))))))
  have lm26 : v7 ∨ ¬v21 ∨ ¬v8 := by
    by_cases hpos_0 : v7
    · exact Or.inl hpos_0
    · have h_lm26_0 : ¬v7 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v21
      · exact Or.inl hpos_1
      · have h_lm26_1 : v21 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm26_2
        have u_lm26_0 : v6 := (c3.elim id (fun r_0 => ((h_lm26_0 r_0)).elim))
        exact (c38.elim (fun hl => ((hl u_lm26_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm26_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm26_1)).elim) (fun r_2 => (h_lm26_0 r_2)))))))
  have lm27 : v17 ∨ ¬v32 ∨ ¬v16 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm27_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v32
      · exact Or.inl hpos_1
      · have h_lm27_1 : v32 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm27_2
        have u_lm27_0 : v18 := (c12.elim (fun hl => ((h_lm27_0 hl)).elim) (fun r_0 => r_0))
        exact (c94.elim (fun hl => ((hl h_lm27_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm27_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm27_1)).elim) (fun r_2 => (h_lm27_0 r_2)))))))
  have lm28 : v10 ∨ ¬v7 ∨ ¬v8 ∨ ¬v9 := by
    by_cases hpos_0 : v10
    · exact Or.inl hpos_0
    · have h_lm28_0 : ¬v10 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v7
      · exact Or.inl hpos_1
      · have h_lm28_1 : v7 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v8
        · exact Or.inl hpos_2
        · have h_lm28_2 : v8 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm28_3
          have u_lm28_0 : v11 := (c6.elim (fun hl => ((h_lm28_0 hl)).elim) (fun r_0 => r_0))
          have u_lm28_1 : ¬v22 := (c43.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_2)).elim) (fun r_1 => r_1))))
          have u_lm28_2 : v21 := (c14.elim id (fun r_0 => ((u_lm28_1 r_0)).elim))
          have u_lm28_3 : v23 := (c15.elim (fun hl => ((u_lm28_1 hl)).elim) (fun r_0 => r_0))
          have u_lm28_4 : ¬v24 := (c47.elim (fun hl => ((hl h_lm28_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_3)).elim) (fun r_1 => r_1))))
          have u_lm28_5 : v25 := (c17.elim (fun hl => ((u_lm28_4 hl)).elim) (fun r_0 => r_0))
          have u_lm28_6 : ¬v30 := (c60.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm28_3)).elim) (fun r_2 => r_2))))))
          have u_lm28_7 : ¬v44 := (c78.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm28_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm28_0)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((h_lm28_0 r_4)).elim))))))))))
          have u_lm28_8 : ¬v39 := (c116.elim (fun hl => ((hl u_lm28_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_3)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm28_1 r_2)).elim))))))
          have u_lm28_9 : ¬v43 := (c123.elim (fun hl => ((hl u_lm28_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm28_4 r_2)).elim))))))
          have u_lm28_10 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 h_lm28_1)).elim))
          have u_lm28_11 : ¬v63 := (c177.elim id (fun r_0 => ((h_lm28_0 r_0)).elim))
          have u_lm28_12 : ¬v64 := (c183.elim id (fun r_0 => ((r_0 h_lm28_2)).elim))
          have u_lm28_13 : ¬v65 := (c185.elim id (fun r_0 => ((u_lm28_4 r_0)).elim))
          exact (c187.elim (fun hl => ((u_lm28_7 hl)).elim) (fun r_0 => (u_lm28_13 r_0)))
  have lm29 : ¬v2 ∨ ¬v10 ∨ ¬v9 := by
    by_cases hpos_0 : ¬v2
    · exact Or.inl hpos_0
    · have h_lm29_0 : v2 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v10
      · exact Or.inl hpos_1
      · have h_lm29_1 : v10 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm29_2
        have u_lm29_0 : ¬v3 := (c25.elim (fun hl => ((hl h_lm29_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm29_2)).elim))))
        have u_lm29_1 : v4 := (c1.elim (fun hl => ((u_lm29_0 hl)).elim) (fun r_0 => r_0))
        exact (c26.elim (fun hl => ((hl h_lm29_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm29_1)).elim) (fun r_2 => (u_lm29_0 r_2)))))))
  have lm30 : v2 ∨ v3 ∨ ¬v1 ∨ ¬v9 := by
    by_cases hpos_0 : v2
    · exact Or.inl hpos_0
    · have h_lm30_0 : ¬v2 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v3
      · exact Or.inl hpos_1
      · have h_lm30_1 : ¬v3 := hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v1
        · exact Or.inl hpos_2
        · have h_lm30_2 : v1 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm30_3
          have u_lm30_0 : v4 := (c1.elim (fun hl => ((h_lm30_1 hl)).elim) (fun r_0 => r_0))
          exact (c23.elim (fun hl => ((hl h_lm30_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm30_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((h_lm30_0 hl)).elim) (fun r_3 => (h_lm30_1 r_3)))))))))
  have lm31 : v2 ∨ ¬v8 ∨ ¬v9 := by
    by_cases hpos_0 : v2
    · exact Or.inl hpos_0
    · have h_lm31_0 : ¬v2 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v8
      · exact Or.inl hpos_1
      · have h_lm31_1 : v8 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm31_2
        have u_lm31_0 : v1 := (c0.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
        have u_lm31_1 : ¬v3 := (c22.elim (fun hl => ((hl u_lm31_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl h_lm31_1)).elim) (fun r_2 => (h_lm31_0 r_2)))).elim))))
        exact (lm30.elim (fun hl => ((h_lm31_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm31_1 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm31_0)).elim) (fun r_2 => (r_2 h_lm31_2)))))))
  have lm32 : ¬v8 ∨ ¬v16 := by
    by_cases hpos_0 : ¬v8
    · exact Or.inl hpos_0
    · have h_lm32_0 : v8 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm32_1
      have u_lm32_0 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 h_lm32_0)).elim))
      have u_lm32_1 : ¬v64 := (c183.elim id (fun r_0 => ((r_0 h_lm32_0)).elim))
      have u_lm32_2 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm32_0 hl)).elim) (fun r_1 => (u_lm32_1 r_1)))).elim))
      have u_lm32_3 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 h_lm32_0)).elim))
      have u_lm32_4 : ¬v76 := lm18
      have u_lm32_5 : v28 := (lm22.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
      have u_lm32_6 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_7 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_8 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_9 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm32_7 hl)).elim) (fun r_1 => (u_lm32_8 r_1)))).elim))
      have u_lm32_10 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_11 : ¬v72 := (c217.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_12 : ¬v74 := (c226.elim id (fun r_0 => ((r_0 u_lm32_5)).elim))
      have u_lm32_13 : ¬v29 := (lm15.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_5)).elim) (fun r_1 => r_1))))
      have u_lm32_14 : v15 := (lm23.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
      have u_lm32_15 : v9 := (lm25.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
      have u_lm32_16 : ¬v24 := (c47.elim (fun hl => ((hl h_lm32_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_15)).elim) (fun r_1 => r_1))))
      have u_lm32_17 : v25 := (c17.elim (fun hl => ((u_lm32_16 hl)).elim) (fun r_0 => r_0))
      have u_lm32_18 : ¬v43 := (c123.elim (fun hl => ((hl u_lm32_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_17)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm32_16 r_2)).elim))))))
      have u_lm32_19 : ¬v65 := (c185.elim id (fun r_0 => ((u_lm32_16 r_0)).elim))
      have u_lm32_20 : v44 := (c187.elim id (fun r_0 => ((u_lm32_19 r_0)).elim))
      have u_lm32_21 : v2 := (lm31.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm32_0)).elim) (fun r_1 => (r_1 u_lm32_15)))).elim))
      have u_lm32_22 : ¬v3 := (c25.elim (fun hl => ((hl u_lm32_21)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm32_15)).elim))))
      have u_lm32_23 : v4 := (c1.elim (fun hl => ((u_lm32_22 hl)).elim) (fun r_0 => r_0))
      have u_lm32_24 : ¬v10 := (c26.elim (fun hl => ((hl u_lm32_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_23)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm32_22 r_2)).elim))))))
      have u_lm32_25 : v11 := (c6.elim (fun hl => ((u_lm32_24 hl)).elim) (fun r_0 => r_0))
      have u_lm32_26 : ¬v7 := (c78.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm32_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm32_15)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm32_25)).elim) (fun r_3 => (r_3.elim (fun hl => ((hl u_lm32_20)).elim) (fun r_4 => (u_lm32_24 r_4)))))))))).elim))
      have u_lm32_27 : v6 := (c3.elim id (fun r_0 => ((u_lm32_26 r_0)).elim))
      have u_lm32_28 : ¬v21 := (c38.elim (fun hl => ((hl u_lm32_27)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm32_26 r_2)).elim))))))
      have u_lm32_29 : v22 := (c14.elim (fun hl => ((u_lm32_28 hl)).elim) (fun r_0 => r_0))
      have u_lm32_30 : ¬v40 := (c119.elim (fun hl => ((hl u_lm32_29)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_2)).elim) (fun r_1 => r_1))))
      have u_lm32_31 : ¬v20 := (c129.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm32_29)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm32_2)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm32_9)).elim) (fun r_3 => (u_lm32_28 r_3)))))))).elim))
      have u_lm32_32 : v57 := (c155.elim (fun hl => ((u_lm32_26 hl)).elim) (fun r_0 => r_0))
      have u_lm32_33 : v1 := (c153.elim (fun hl => ((hl u_lm32_32)).elim) (fun r_0 => r_0))
      have u_lm32_34 : ¬v17 := (c31.elim (fun hl => ((hl u_lm32_33)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_21)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm32_23)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm32_22 r_3)).elim))))))))
      have u_lm32_35 : v18 := (c12.elim (fun hl => ((u_lm32_34 hl)).elim) (fun r_0 => r_0))
      have u_lm32_36 : ¬v32 := (c94.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_35)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm32_34 r_2)).elim))))))
      have u_lm32_37 : v31 := (c20.elim id (fun r_0 => ((u_lm32_36 r_0)).elim))
      have u_lm32_38 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 u_lm32_21)).elim))
      have u_lm32_39 : v60 := (c168.elim (fun hl => ((u_lm32_24 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm32_38 hl)).elim) (fun r_1 => r_1))))
      have u_lm32_40 : ¬v61 := (c170.elim id (fun r_0 => ((u_lm32_26 r_0)).elim))
      exact (c171.elim (fun hl => ((u_lm32_31 hl)).elim) (fun r_0 => (u_lm32_40 r_0)))
  have lm33 : ¬v16 := by
    intro h_lm33_0
    have u_lm33_0 : ¬v76 := lm18
    have u_lm33_1 : v28 := (lm22.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_2 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_3 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_4 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_5 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_3 hl)).elim) (fun r_1 => (u_lm33_4 r_1)))).elim))
    have u_lm33_6 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_7 : ¬v72 := (c217.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_8 : ¬v74 := (c226.elim id (fun r_0 => ((r_0 u_lm33_1)).elim))
    have u_lm33_9 : ¬v29 := (lm15.elim (fun hl => ((hl h_lm33_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_1)).elim) (fun r_1 => r_1))))
    have u_lm33_10 : v15 := (lm23.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_11 : v9 := (lm25.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_12 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 u_lm33_11)).elim))
    have u_lm33_13 : ¬v8 := (lm32.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_14 : v58 := (c159.elim (fun hl => ((u_lm33_13 hl)).elim) (fun r_0 => r_0))
    have u_lm33_15 : v1 := (c156.elim (fun hl => ((hl u_lm33_14)).elim) (fun r_0 => r_0))
    have u_lm33_16 : v3 := (c157.elim (fun hl => ((hl u_lm33_14)).elim) (fun r_0 => r_0))
    have u_lm33_17 : ¬v2 := (c25.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm33_16)).elim) (fun r_1 => (r_1 u_lm33_11)))).elim))
    have u_lm33_18 : ¬v57 := (c154.elim id (fun r_0 => ((u_lm33_17 r_0)).elim))
    have u_lm33_19 : v7 := (c155.elim id (fun r_0 => ((u_lm33_18 r_0)).elim))
    have u_lm33_20 : ¬v23 := (c44.elim (fun hl => ((hl u_lm33_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_11)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm33_13 r_2)).elim))))))
    have u_lm33_21 : v22 := (c15.elim id (fun r_0 => ((u_lm33_20 r_0)).elim))
    have u_lm33_22 : v24 := (c16.elim (fun hl => ((u_lm33_20 hl)).elim) (fun r_0 => r_0))
    have u_lm33_23 : ¬v6 := (c50.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm33_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_11)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm33_1)).elim) (fun r_3 => (u_lm33_13 r_3)))))))).elim))
    have u_lm33_24 : ¬v41 := (c120.elim (fun hl => ((hl u_lm33_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_22)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm33_20 r_2)).elim))))))
    have u_lm33_25 : ¬v59 := (c163.elim id (fun r_0 => ((r_0 u_lm33_16)).elim))
    have u_lm33_26 : ¬v60 := (c165.elim id (fun r_0 => ((u_lm33_17 r_0)).elim))
    have u_lm33_27 : v10 := (c168.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_25 hl)).elim) (fun r_1 => (u_lm33_26 r_1)))).elim))
    have u_lm33_28 : ¬v32 := (c63.elim (fun hl => ((hl u_lm33_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_27)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm33_13 r_3)).elim))))))))
    have u_lm33_29 : v31 := (c20.elim id (fun r_0 => ((u_lm33_28 r_0)).elim))
    have u_lm33_30 : ¬v17 := (c93.elim (fun hl => ((hl h_lm33_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm33_29)).elim))))
    have u_lm33_31 : v18 := (c12.elim (fun hl => ((u_lm33_30 hl)).elim) (fun r_0 => r_0))
    have u_lm33_32 : ¬v4 := (c33.elim (fun hl => ((hl u_lm33_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_16)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm33_31)).elim) (fun r_3 => (u_lm33_17 r_3)))).elim))))))
    have u_lm33_33 : v5 := (c2.elim (fun hl => ((u_lm33_32 hl)).elim) (fun r_0 => r_0))
    have u_lm33_34 : ¬v12 := (c29.elim (fun hl => ((hl u_lm33_16)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_33)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm33_32 r_2)).elim))))))
    have u_lm33_35 : v11 := (c7.elim id (fun r_0 => ((u_lm33_34 r_0)).elim))
    have u_lm33_36 : ¬v19 := (c34.elim (fun hl => ((hl u_lm33_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_16)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_33)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((u_lm33_17 hl)).elim) (fun r_4 => (u_lm33_32 r_4)))).elim))))))))
    have u_lm33_37 : ¬v61 := (c169.elim id (fun r_0 => ((u_lm33_23 r_0)).elim))
    have u_lm33_38 : v20 := (c171.elim id (fun r_0 => ((u_lm33_37 r_0)).elim))
    have u_lm33_39 : ¬v62 := (c172.elim id (fun r_0 => ((u_lm33_23 r_0)).elim))
    have u_lm33_40 : v21 := (c175.elim id (fun r_0 => ((u_lm33_39 r_0)).elim))
    have u_lm33_41 : ¬v36 := (c110.elim (fun hl => ((hl u_lm33_38)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_40)).elim) (fun r_1 => r_1))))
    have u_lm33_42 : ¬v38 := (c115.elim (fun hl => ((hl u_lm33_40)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_21)).elim) (fun r_1 => r_1))))
    have u_lm33_43 : ¬v51 := (c125.elim (fun hl => ((hl u_lm33_38)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_40)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_21)).elim) (fun r_2 => r_2))))))
    have u_lm33_44 : ¬v55 := (c135.elim (fun hl => ((hl u_lm33_40)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_21)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_22)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm33_20 r_3)).elim))))))))
    have u_lm33_45 : v64 := (c184.elim (fun hl => ((u_lm33_20 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm33_12 hl)).elim) (fun r_1 => r_1))))
    have u_lm33_46 : v66 := (c191.elim (fun hl => ((u_lm33_43 hl)).elim) (fun r_0 => r_0))
    have u_lm33_47 : v26 := (c188.elim (fun hl => ((hl u_lm33_46)).elim) (fun r_0 => r_0))
    have u_lm33_48 : ¬v27 := (c190.elim (fun hl => ((hl u_lm33_46)).elim) (fun r_0 => r_0))
    have u_lm33_49 : ¬v68 := (c196.elim id (fun r_0 => ((u_lm33_48 r_0)).elim))
    have u_lm33_50 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_2 hl)).elim) (fun r_1 => (u_lm33_49 r_1)))).elim))
    have u_lm33_51 : v73 := (c223.elim (fun hl => ((u_lm33_44 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm33_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm33_7 hl)).elim) (fun r_2 => r_2))))))
    have u_lm33_52 : v30 := (c221.elim (fun hl => ((hl u_lm33_51)).elim) (fun r_0 => r_0))
    have u_lm33_53 : ¬v75 := (c233.elim id (fun r_0 => ((r_0 u_lm33_52)).elim))
    have u_lm33_54 : v56 := (c236.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_8 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm33_53 hl)).elim) (fun r_2 => (u_lm33_0 r_2)))))).elim))
    have u_lm33_55 : ¬v14 := (c109.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm33_10)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm33_0)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm33_31)).elim) (fun r_3 => (r_3.elim (fun hl => ((hl u_lm33_54)).elim) (fun r_4 => (u_lm33_30 r_4)))))))))).elim))
    have u_lm33_56 : v13 := (c8.elim id (fun r_0 => ((u_lm33_55 r_0)).elim))
    exact (c79.elim (fun hl => ((hl u_lm33_56)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm33_10)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_47)).elim) (fun r_2 => (u_lm33_55 r_2)))))))
  have lm34 : v15 := by
    by_contra h_lm34_0
    have u_lm34_0 : v14 := (c9.elim id (fun r_0 => ((h_lm34_0 r_0)).elim))
    have u_lm34_1 : v16 := (c10.elim (fun hl => ((h_lm34_0 hl)).elim) (fun r_0 => r_0))
    exact (lm23.elim (fun hl => ((h_lm34_0 hl)).elim) (fun r_0 => (r_0 u_lm34_1)))
  have lm35 : v17 := by
    by_contra h_lm35_0
    have u_lm35_0 : v16 := (c11.elim id (fun r_0 => ((h_lm35_0 r_0)).elim))
    exact (lm33 u_lm35_0)
  have lm36 : ¬v30 := by
    intro h_lm36_0
    have u_lm36_0 : ¬v71 := (c213.elim id (fun r_0 => ((r_0 h_lm36_0)).elim))
    have u_lm36_1 : ¬v72 := (c219.elim id (fun r_0 => ((r_0 h_lm36_0)).elim))
    have u_lm36_2 : ¬v74 := (c228.elim id (fun r_0 => ((r_0 h_lm36_0)).elim))
    have u_lm36_3 : ¬v75 := (c233.elim id (fun r_0 => ((r_0 h_lm36_0)).elim))
    have u_lm36_4 : v16 := (lm17.elim id (fun r_0 => ((r_0 h_lm36_0)).elim))
    exact (lm33 u_lm36_4)
  have lm37 : ¬v69 := by
    intro h_lm37_0
    have u_lm37_0 : v26 := (c199.elim (fun hl => ((hl h_lm37_0)).elim) (fun r_0 => r_0))
    have u_lm37_1 : v30 := (c200.elim (fun hl => ((hl h_lm37_0)).elim) (fun r_0 => r_0))
    exact (lm36 u_lm37_1)
  have lm38 : ¬v73 := by
    intro h_lm38_0
    have u_lm38_0 : v28 := (c220.elim (fun hl => ((hl h_lm38_0)).elim) (fun r_0 => r_0))
    have u_lm38_1 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm38_0)).elim))
    have u_lm38_2 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm38_0)).elim))
    have u_lm38_3 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm38_0)).elim))
    have u_lm38_4 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm38_2 hl)).elim) (fun r_1 => (u_lm38_3 r_1)))).elim))
    have u_lm38_5 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm38_0)).elim))
    have u_lm38_6 : ¬v72 := (c217.elim id (fun r_0 => ((r_0 u_lm38_0)).elim))
    have u_lm38_7 : v30 := (c221.elim (fun hl => ((hl h_lm38_0)).elim) (fun r_0 => r_0))
    exact (lm36 u_lm38_7)
  have lm39 : v2 ∨ ¬v9 := by
    by_cases hpos_0 : v2
    · exact Or.inl hpos_0
    · have h_lm39_0 : ¬v2 := hpos_0
      refine Or.inr ?_
      intro h_lm39_1
      have u_lm39_0 : v1 := (c0.elim id (fun r_0 => ((h_lm39_0 r_0)).elim))
      have u_lm39_1 : ¬v57 := (c154.elim id (fun r_0 => ((h_lm39_0 r_0)).elim))
      have u_lm39_2 : v7 := (c155.elim id (fun r_0 => ((u_lm39_1 r_0)).elim))
      have u_lm39_3 : ¬v60 := (c165.elim id (fun r_0 => ((h_lm39_0 r_0)).elim))
      have u_lm39_4 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 u_lm39_2)).elim))
      have u_lm39_5 : v21 := (c175.elim id (fun r_0 => ((u_lm39_4 r_0)).elim))
      have u_lm39_6 : ¬v63 := (c178.elim id (fun r_0 => ((r_0 u_lm39_2)).elim))
      have u_lm39_7 : ¬v76 := (lm12.elim (fun hl => ((hl h_lm39_1)).elim) (fun r_0 => r_0))
      have u_lm39_8 : v28 := (lm21.elim (fun hl => ((hl h_lm39_1)).elim) (fun r_0 => r_0))
      have u_lm39_9 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_10 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_11 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_12 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm39_10 hl)).elim) (fun r_1 => (u_lm39_11 r_1)))).elim))
      have u_lm39_13 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_14 : ¬v72 := (c217.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_15 : ¬v74 := (c226.elim id (fun r_0 => ((r_0 u_lm39_8)).elim))
      have u_lm39_16 : v3 := (lm30.elim (fun hl => ((h_lm39_0 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl u_lm39_0)).elim) (fun r_2 => (r_2 h_lm39_1)))).elim))))
      have u_lm39_17 : ¬v8 := (c22.elim (fun hl => ((hl u_lm39_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_16)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm39_0 r_2)).elim))))))
      have u_lm39_18 : ¬v23 := (c44.elim (fun hl => ((hl u_lm39_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm39_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm39_17 r_2)).elim))))))
      have u_lm39_19 : v22 := (c15.elim id (fun r_0 => ((u_lm39_18 r_0)).elim))
      have u_lm39_20 : v24 := (c16.elim (fun hl => ((u_lm39_18 hl)).elim) (fun r_0 => r_0))
      have u_lm39_21 : ¬v6 := (c50.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm39_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm39_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm39_8)).elim) (fun r_3 => (u_lm39_17 r_3)))))))).elim))
      have u_lm39_22 : ¬v38 := (c115.elim (fun hl => ((hl u_lm39_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_19)).elim) (fun r_1 => r_1))))
      have u_lm39_23 : ¬v41 := (c120.elim (fun hl => ((hl u_lm39_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_20)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm39_18 r_2)).elim))))))
      have u_lm39_24 : ¬v55 := (c135.elim (fun hl => ((hl u_lm39_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm39_20)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm39_18 r_3)).elim))))))))
      have u_lm39_25 : v58 := (c159.elim (fun hl => ((u_lm39_17 hl)).elim) (fun r_0 => r_0))
      have u_lm39_26 : ¬v59 := (c163.elim id (fun r_0 => ((r_0 u_lm39_16)).elim))
      have u_lm39_27 : v10 := (c168.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm39_26 hl)).elim) (fun r_1 => (u_lm39_3 r_1)))).elim))
      have u_lm39_28 : ¬v32 := (c63.elim (fun hl => ((hl u_lm39_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm39_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm39_27)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm39_17 r_3)).elim))))))))
      have u_lm39_29 : v31 := (c20.elim id (fun r_0 => ((u_lm39_28 r_0)).elim))
      have u_lm39_30 : ¬v61 := (c169.elim id (fun r_0 => ((u_lm39_21 r_0)).elim))
      have u_lm39_31 : v20 := (c171.elim id (fun r_0 => ((u_lm39_30 r_0)).elim))
      have u_lm39_32 : ¬v36 := (c110.elim (fun hl => ((hl u_lm39_31)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_5)).elim) (fun r_1 => r_1))))
      have u_lm39_33 : ¬v51 := (c125.elim (fun hl => ((hl u_lm39_31)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_5)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm39_19)).elim) (fun r_2 => r_2))))))
      have u_lm39_34 : v64 := (c184.elim (fun hl => ((u_lm39_18 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm39_6 hl)).elim) (fun r_1 => r_1))))
      have u_lm39_35 : v66 := (c191.elim (fun hl => ((u_lm39_33 hl)).elim) (fun r_0 => r_0))
      have u_lm39_36 : v26 := (c188.elim (fun hl => ((hl u_lm39_35)).elim) (fun r_0 => r_0))
      have u_lm39_37 : ¬v27 := (c190.elim (fun hl => ((hl u_lm39_35)).elim) (fun r_0 => r_0))
      have u_lm39_38 : ¬v68 := (c196.elim id (fun r_0 => ((u_lm39_37 r_0)).elim))
      have u_lm39_39 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm39_9 hl)).elim) (fun r_1 => (u_lm39_38 r_1)))).elim))
      have u_lm39_40 : v73 := (c223.elim (fun hl => ((u_lm39_24 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm39_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm39_14 hl)).elim) (fun r_2 => r_2))))))
      exact (lm38 u_lm39_40)
  have lm40 : ¬v9 := by
    intro h_lm40_0
    have u_lm40_0 : ¬v63 := (c180.elim id (fun r_0 => ((r_0 h_lm40_0)).elim))
    have u_lm40_1 : ¬v76 := (lm12.elim (fun hl => ((hl h_lm40_0)).elim) (fun r_0 => r_0))
    have u_lm40_2 : v28 := (lm21.elim (fun hl => ((hl h_lm40_0)).elim) (fun r_0 => r_0))
    have u_lm40_3 : ¬v67 := (c195.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_4 : ¬v69 := (c202.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_5 : ¬v70 := (c206.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_6 : v53 := (c207.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm40_4 hl)).elim) (fun r_1 => (u_lm40_5 r_1)))).elim))
    have u_lm40_7 : ¬v71 := (c211.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_8 : ¬v72 := (c217.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_9 : ¬v74 := (c226.elim id (fun r_0 => ((r_0 u_lm40_2)).elim))
    have u_lm40_10 : ¬v16 := lm33
    have u_lm40_11 : v15 := (c10.elim id (fun r_0 => ((u_lm40_10 r_0)).elim))
    have u_lm40_12 : v17 := (c11.elim (fun hl => ((u_lm40_10 hl)).elim) (fun r_0 => r_0))
    have u_lm40_13 : ¬v30 := (lm16.elim (fun hl => ((u_lm40_10 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm40_11)).elim) (fun r_1 => r_1))))
    have u_lm40_14 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm40_13 r_0)).elim))
    have u_lm40_15 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm40_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm40_8 hl)).elim) (fun r_2 => (u_lm40_14 r_2)))))).elim))
    have u_lm40_16 : v2 := (lm39.elim id (fun r_0 => ((r_0 h_lm40_0)).elim))
    have u_lm40_17 : ¬v3 := (c25.elim (fun hl => ((hl u_lm40_16)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm40_0)).elim))))
    have u_lm40_18 : v4 := (c1.elim (fun hl => ((u_lm40_17 hl)).elim) (fun r_0 => r_0))
    have u_lm40_19 : ¬v10 := (c26.elim (fun hl => ((hl u_lm40_16)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm40_18)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm40_17 r_2)).elim))))))
    have u_lm40_20 : v11 := (c6.elim (fun hl => ((u_lm40_19 hl)).elim) (fun r_0 => r_0))
    have u_lm40_21 : ¬v1 := (c31.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm40_16)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm40_18)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm40_12)).elim) (fun r_3 => (u_lm40_17 r_3)))))))).elim))
    have u_lm40_22 : ¬v57 := (c153.elim id (fun r_0 => ((u_lm40_21 r_0)).elim))
    have u_lm40_23 : v7 := (c155.elim id (fun r_0 => ((u_lm40_22 r_0)).elim))
    have u_lm40_24 : ¬v58 := (c156.elim id (fun r_0 => ((u_lm40_21 r_0)).elim))
    have u_lm40_25 : v8 := (c159.elim id (fun r_0 => ((u_lm40_24 r_0)).elim))
    exact (lm28.elim (fun hl => ((u_lm40_19 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm40_23)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm40_25)).elim) (fun r_2 => (r_2 h_lm40_0)))))))
  have lm41 : v8 := by
    by_contra h_lm41_0
    have u_lm41_0 : v9 := (c4.elim (fun hl => ((h_lm41_0 hl)).elim) (fun r_0 => r_0))
    exact (lm40 u_lm41_0)
  have lm42 : v10 := by
    by_contra h_lm42_0
    have u_lm42_0 : v9 := (c5.elim id (fun r_0 => ((h_lm42_0 r_0)).elim))
    exact (lm40 u_lm42_0)
  have lm43 : ¬v64 := by
    intro h_lm43_0
    have u_lm43_0 : v7 := (c181.elim (fun hl => ((hl h_lm43_0)).elim) (fun r_0 => r_0))
    have u_lm43_1 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 u_lm43_0)).elim))
    have u_lm43_2 : v21 := (c175.elim id (fun r_0 => ((u_lm43_1 r_0)).elim))
    have u_lm43_3 : ¬v63 := (c178.elim id (fun r_0 => ((r_0 u_lm43_0)).elim))
    have u_lm43_4 : v9 := (c182.elim (fun hl => ((hl h_lm43_0)).elim) (fun r_0 => r_0))
    exact (lm40 u_lm43_4)
  have lm44 : ¬v25 := by
    intro h_lm44_0
    have u_lm44_0 : v9 := (lm8.elim id (fun r_0 => ((r_0 h_lm44_0)).elim))
    exact (lm40 u_lm44_0)
  have lm45 : ¬v63 := by
    intro h_lm45_0
    have u_lm45_0 : v6 := (c176.elim (fun hl => ((hl h_lm45_0)).elim) (fun r_0 => r_0))
    have u_lm45_1 : v10 := (c177.elim (fun hl => ((hl h_lm45_0)).elim) (fun r_0 => r_0))
    have u_lm45_2 : ¬v7 := (c178.elim (fun hl => ((hl h_lm45_0)).elim) (fun r_0 => r_0))
    have u_lm45_3 : v57 := (c155.elim (fun hl => ((u_lm45_2 hl)).elim) (fun r_0 => r_0))
    have u_lm45_4 : v1 := (c153.elim (fun hl => ((hl u_lm45_3)).elim) (fun r_0 => r_0))
    have u_lm45_5 : v2 := (c154.elim (fun hl => ((hl u_lm45_3)).elim) (fun r_0 => r_0))
    have u_lm45_6 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 u_lm45_5)).elim))
    have u_lm45_7 : v8 := (c159.elim id (fun r_0 => ((u_lm45_6 r_0)).elim))
    exact (c179.elim (fun hl => ((hl h_lm45_0)).elim) (fun r_0 => (r_0 u_lm45_7)))
  have lm46 : ¬v58 := by
    intro h_lm46_0
    have u_lm46_0 : v1 := (c156.elim (fun hl => ((hl h_lm46_0)).elim) (fun r_0 => r_0))
    have u_lm46_1 : v3 := (c157.elim (fun hl => ((hl h_lm46_0)).elim) (fun r_0 => r_0))
    have u_lm46_2 : ¬v2 := (c158.elim (fun hl => ((hl h_lm46_0)).elim) (fun r_0 => r_0))
    have u_lm46_3 : ¬v8 := (c22.elim (fun hl => ((hl u_lm46_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm46_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm46_2 r_2)).elim))))))
    exact (u_lm46_3 lm41)
  have lm47 : v23 := by
    by_contra h_lm47_0
    have u_lm47_0 : v22 := (c15.elim id (fun r_0 => ((h_lm47_0 r_0)).elim))
    have u_lm47_1 : v24 := (c16.elim (fun hl => ((h_lm47_0 hl)).elim) (fun r_0 => r_0))
    have u_lm47_2 : ¬v41 := (c120.elim (fun hl => ((hl u_lm47_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm47_0 r_2)).elim))))))
    have u_lm47_3 : ¬v76 := lm18
    have u_lm47_4 : ¬v16 := lm33
    have u_lm47_5 : v15 := (c10.elim id (fun r_0 => ((u_lm47_4 r_0)).elim))
    have u_lm47_6 : v17 := (c11.elim (fun hl => ((u_lm47_4 hl)).elim) (fun r_0 => r_0))
    have u_lm47_7 : ¬v30 := (lm16.elim (fun hl => ((u_lm47_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_5)).elim) (fun r_1 => r_1))))
    have u_lm47_8 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm47_7 r_0)).elim))
    have u_lm47_9 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm47_7 r_0)).elim))
    have u_lm47_10 : ¬v9 := lm40
    have u_lm47_11 : v8 := (c4.elim id (fun r_0 => ((u_lm47_10 r_0)).elim))
    have u_lm47_12 : v10 := (c5.elim (fun hl => ((u_lm47_10 hl)).elim) (fun r_0 => r_0))
    have u_lm47_13 : ¬v7 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm47_11)).elim) (fun r_1 => (r_1 u_lm47_0)))).elim))
    have u_lm47_14 : v6 := (c3.elim id (fun r_0 => ((u_lm47_13 r_0)).elim))
    have u_lm47_15 : ¬v21 := (c38.elim (fun hl => ((hl u_lm47_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_11)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm47_13 r_2)).elim))))))
    have u_lm47_16 : ¬v25 := (c48.elim (fun hl => ((hl u_lm47_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_12)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm47_10 r_2)).elim))))))
    have u_lm47_17 : v57 := (c155.elim (fun hl => ((u_lm47_13 hl)).elim) (fun r_0 => r_0))
    have u_lm47_18 : v1 := (c153.elim (fun hl => ((hl u_lm47_17)).elim) (fun r_0 => r_0))
    have u_lm47_19 : v2 := (c154.elim (fun hl => ((hl u_lm47_17)).elim) (fun r_0 => r_0))
    have u_lm47_20 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 u_lm47_19)).elim))
    have u_lm47_21 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 u_lm47_19)).elim))
    have u_lm47_22 : ¬v61 := (c170.elim id (fun r_0 => ((u_lm47_13 r_0)).elim))
    have u_lm47_23 : v20 := (c171.elim id (fun r_0 => ((u_lm47_22 r_0)).elim))
    have u_lm47_24 : ¬v37 := (c111.elim (fun hl => ((hl u_lm47_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm47_15 r_2)).elim))))))
    have u_lm47_25 : ¬v54 := (c130.elim (fun hl => ((hl u_lm47_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm47_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm47_1)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((u_lm47_15 hl)).elim) (fun r_4 => (h_lm47_0 r_4)))).elim))))))))
    have u_lm47_26 : v62 := (c175.elim (fun hl => ((u_lm47_15 hl)).elim) (fun r_0 => r_0))
    have u_lm47_27 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm47_11)).elim))
    have u_lm47_28 : ¬v64 := (c181.elim id (fun r_0 => ((u_lm47_13 r_0)).elim))
    exact (c184.elim (fun hl => ((h_lm47_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm47_27 hl)).elim) (fun r_1 => (u_lm47_28 r_1)))))
  have lm48 : v24 := by
    by_contra h_lm48_0
    have u_lm48_0 : v23 := (c16.elim id (fun r_0 => ((h_lm48_0 r_0)).elim))
    have u_lm48_1 : v25 := (c17.elim (fun hl => ((h_lm48_0 hl)).elim) (fun r_0 => r_0))
    exact (lm44 u_lm48_1)
  have lm49 : ¬v65 := by
    intro h_lm49_0
    have u_lm49_0 : v24 := (c185.elim (fun hl => ((hl h_lm49_0)).elim) (fun r_0 => r_0))
    have u_lm49_1 : v25 := (c186.elim (fun hl => ((hl h_lm49_0)).elim) (fun r_0 => r_0))
    exact (lm44 u_lm49_1)
  have lm50 : ¬v42 := by
    intro h_lm50_0
    have u_lm50_0 : ¬v76 := lm18
    have u_lm50_1 : ¬v16 := lm33
    have u_lm50_2 : v15 := (c10.elim id (fun r_0 => ((u_lm50_1 r_0)).elim))
    have u_lm50_3 : v17 := (c11.elim (fun hl => ((u_lm50_1 hl)).elim) (fun r_0 => r_0))
    have u_lm50_4 : ¬v30 := (lm16.elim (fun hl => ((u_lm50_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm50_2)).elim) (fun r_1 => r_1))))
    have u_lm50_5 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm50_4 r_0)).elim))
    have u_lm50_6 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm50_4 r_0)).elim))
    have u_lm50_7 : ¬v9 := lm40
    have u_lm50_8 : v8 := (c4.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_9 : v10 := (c5.elim (fun hl => ((u_lm50_7 hl)).elim) (fun r_0 => r_0))
    have u_lm50_10 : ¬v25 := (c48.elim (fun hl => ((hl u_lm50_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm50_9)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm50_7 r_2)).elim))))))
    have u_lm50_11 : v24 := (c17.elim id (fun r_0 => ((u_lm50_10 r_0)).elim))
    have u_lm50_12 : ¬v23 := (c122.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm50_11)).elim) (fun r_1 => (r_1 h_lm50_0)))).elim))
    exact (u_lm50_12 lm47)
  have lm51 : v44 := by
    by_contra h_lm51_0
    have u_lm51_0 : v65 := (c187.elim (fun hl => ((h_lm51_0 hl)).elim) (fun r_0 => r_0))
    exact (lm49 u_lm51_0)
  have lm52 : v3 ∨ ¬v2 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm52_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      intro h_lm52_1
      have u_lm52_0 : v4 := (c1.elim (fun hl => ((h_lm52_0 hl)).elim) (fun r_0 => r_0))
      have u_lm52_1 : ¬v10 := (c26.elim (fun hl => ((hl h_lm52_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm52_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm52_0 r_2)).elim))))))
      exact (u_lm52_1 lm42)
  have lm53 : v7 ∨ ¬v2 := by
    by_cases hpos_0 : v7
    · exact Or.inl hpos_0
    · have h_lm53_0 : ¬v7 := hpos_0
      refine Or.inr ?_
      intro h_lm53_1
      have u_lm53_0 : v6 := (c3.elim id (fun r_0 => ((h_lm53_0 r_0)).elim))
      have u_lm53_1 : v57 := (c155.elim (fun hl => ((h_lm53_0 hl)).elim) (fun r_0 => r_0))
      have u_lm53_2 : v1 := (c153.elim (fun hl => ((hl u_lm53_1)).elim) (fun r_0 => r_0))
      have u_lm53_3 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 h_lm53_1)).elim))
      have u_lm53_4 : v8 := (c159.elim id (fun r_0 => ((u_lm53_3 r_0)).elim))
      have u_lm53_5 : ¬v21 := (c38.elim (fun hl => ((hl u_lm53_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_4)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm53_0 r_2)).elim))))))
      have u_lm53_6 : v22 := (c14.elim (fun hl => ((u_lm53_5 hl)).elim) (fun r_0 => r_0))
      have u_lm53_7 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 h_lm53_1)).elim))
      have u_lm53_8 : ¬v61 := (c170.elim id (fun r_0 => ((h_lm53_0 r_0)).elim))
      have u_lm53_9 : v20 := (c171.elim id (fun r_0 => ((u_lm53_8 r_0)).elim))
      have u_lm53_10 : ¬v37 := (c111.elim (fun hl => ((hl u_lm53_9)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_6)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm53_5 r_2)).elim))))))
      have u_lm53_11 : v62 := (c175.elim (fun hl => ((u_lm53_5 hl)).elim) (fun r_0 => r_0))
      have u_lm53_12 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm53_4)).elim))
      have u_lm53_13 : ¬v64 := (c181.elim id (fun r_0 => ((h_lm53_0 r_0)).elim))
      have u_lm53_14 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm53_12 hl)).elim) (fun r_1 => (u_lm53_13 r_1)))).elim))
      have u_lm53_15 : ¬v40 := (c119.elim (fun hl => ((hl u_lm53_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_14)).elim) (fun r_1 => r_1))))
      have u_lm53_16 : ¬v53 := (c129.elim (fun hl => ((hl u_lm53_9)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_6)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm53_14)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm53_5 r_3)).elim))))))))
      have u_lm53_17 : ¬v76 := (lm13.elim (fun hl => ((h_lm53_0 hl)).elim) (fun r_0 => r_0))
      have u_lm53_18 : ¬v16 := (lm32.elim (fun hl => ((hl u_lm53_4)).elim) (fun r_0 => r_0))
      have u_lm53_19 : v15 := (c10.elim id (fun r_0 => ((u_lm53_18 r_0)).elim))
      have u_lm53_20 : v17 := (c11.elim (fun hl => ((u_lm53_18 hl)).elim) (fun r_0 => r_0))
      have u_lm53_21 : ¬v30 := (lm16.elim (fun hl => ((u_lm53_18 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_19)).elim) (fun r_1 => r_1))))
      have u_lm53_22 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm53_21 r_0)).elim))
      have u_lm53_23 : v70 := (c207.elim (fun hl => ((u_lm53_16 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm53_22 hl)).elim) (fun r_1 => r_1))))
      have u_lm53_24 : v27 := (c204.elim (fun hl => ((hl u_lm53_23)).elim) (fun r_0 => r_0))
      have u_lm53_25 : ¬v14 := (c84.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm53_19)).elim) (fun r_1 => (r_1 u_lm53_24)))).elim))
      have u_lm53_26 : v13 := (c8.elim id (fun r_0 => ((u_lm53_25 r_0)).elim))
      have u_lm53_27 : ¬v26 := (c79.elim (fun hl => ((hl u_lm53_26)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_19)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm53_25 r_2)).elim))))))
      have u_lm53_28 : ¬v66 := (c188.elim id (fun r_0 => ((u_lm53_27 r_0)).elim))
      have u_lm53_29 : v51 := (c191.elim id (fun r_0 => ((u_lm53_28 r_0)).elim))
      have u_lm53_30 : ¬v67 := (c192.elim id (fun r_0 => ((u_lm53_27 r_0)).elim))
      have u_lm53_31 : v29 := (c205.elim (fun hl => ((hl u_lm53_23)).elim) (fun r_0 => r_0))
      have u_lm53_32 : ¬v9 := (c54.elim (fun hl => ((hl u_lm53_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_4)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm53_31)).elim) (fun r_3 => (h_lm53_0 r_3)))).elim))))))
      have u_lm53_33 : v10 := (c5.elim (fun hl => ((u_lm53_32 hl)).elim) (fun r_0 => r_0))
      have u_lm53_34 : ¬v25 := (c48.elim (fun hl => ((hl u_lm53_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_33)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm53_32 r_2)).elim))))))
      have u_lm53_35 : v24 := (c17.elim id (fun r_0 => ((u_lm53_34 r_0)).elim))
      have u_lm53_36 : ¬v42 := (c122.elim (fun hl => ((hl u_lm53_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_35)).elim) (fun r_1 => r_1))))
      have u_lm53_37 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm53_34 r_0)).elim))
      have u_lm53_38 : v44 := (c187.elim id (fun r_0 => ((u_lm53_37 r_0)).elim))
      have u_lm53_39 : ¬v11 := (c76.elim (fun hl => ((hl u_lm53_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_4)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm53_33)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm53_38)).elim) (fun r_4 => (r_4.elim (fun hl => ((h_lm53_0 hl)).elim) (fun r_5 => (u_lm53_32 r_5)))))).elim))))))))
      have u_lm53_40 : v12 := (c7.elim (fun hl => ((u_lm53_39 hl)).elim) (fun r_0 => r_0))
      have u_lm53_41 : ¬v28 := (c206.elim (fun hl => ((hl u_lm53_23)).elim) (fun r_0 => r_0))
      have u_lm53_42 : ¬v68 := (c197.elim id (fun r_0 => ((u_lm53_41 r_0)).elim))
      have u_lm53_43 : v52 := (c198.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm53_30 hl)).elim) (fun r_1 => (u_lm53_42 r_1)))).elim))
      have u_lm53_44 : ¬v71 := (c208.elim id (fun r_0 => ((u_lm53_27 r_0)).elim))
      have u_lm53_45 : ¬v72 := (c218.elim id (fun r_0 => ((r_0 u_lm53_31)).elim))
      have u_lm53_46 : ¬v73 := (c220.elim id (fun r_0 => ((u_lm53_41 r_0)).elim))
      have u_lm53_47 : v55 := (c223.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm53_44 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm53_45 hl)).elim) (fun r_2 => (u_lm53_46 r_2)))))).elim))
      have u_lm53_48 : ¬v74 := (c227.elim id (fun r_0 => ((r_0 u_lm53_31)).elim))
      have u_lm53_49 : ¬v75 := (c230.elim id (fun r_0 => ((u_lm53_41 r_0)).elim))
      have u_lm53_50 : v56 := (c236.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm53_48 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm53_49 hl)).elim) (fun r_2 => (u_lm53_17 r_2)))))).elim))
      have u_lm53_51 : ¬v18 := (c107.elim (fun hl => ((hl u_lm53_26)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_19)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm53_20)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm53_50)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm53_25 hl)).elim) (fun r_5 => (u_lm53_18 r_5)))))).elim))))))))
      have u_lm53_52 : v19 := (c13.elim (fun hl => ((u_lm53_51 hl)).elim) (fun r_0 => r_0))
      have u_lm53_53 : v3 := (lm52.elim id (fun r_0 => ((r_0 h_lm53_1)).elim))
      have u_lm53_54 : ¬v4 := (c35.elim (fun hl => ((hl h_lm53_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_53)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm53_52)).elim))))))
      have u_lm53_55 : v5 := (c2.elim (fun hl => ((u_lm53_54 hl)).elim) (fun r_0 => r_0))
      exact (c29.elim (fun hl => ((hl u_lm53_53)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm53_55)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm53_40)).elim) (fun r_2 => (u_lm53_54 r_2)))))))
  have lm54 : ¬v74 := by
    intro h_lm54_0
    have u_lm54_0 : v27 := (c224.elim (fun hl => ((hl h_lm54_0)).elim) (fun r_0 => r_0))
    have u_lm54_1 : ¬v66 := (c190.elim id (fun r_0 => ((r_0 u_lm54_0)).elim))
    have u_lm54_2 : v51 := (c191.elim id (fun r_0 => ((u_lm54_1 r_0)).elim))
    have u_lm54_3 : ¬v67 := (c194.elim id (fun r_0 => ((r_0 u_lm54_0)).elim))
    have u_lm54_4 : ¬v69 := (c201.elim id (fun r_0 => ((r_0 u_lm54_0)).elim))
    have u_lm54_5 : ¬v71 := (c210.elim id (fun r_0 => ((r_0 u_lm54_0)).elim))
    have u_lm54_6 : v32 := (c225.elim (fun hl => ((hl h_lm54_0)).elim) (fun r_0 => r_0))
    have u_lm54_7 : ¬v28 := (c226.elim (fun hl => ((hl h_lm54_0)).elim) (fun r_0 => r_0))
    have u_lm54_8 : v29 := (c19.elim (fun hl => ((u_lm54_7 hl)).elim) (fun r_0 => r_0))
    exact (c227.elim (fun hl => ((hl h_lm54_0)).elim) (fun r_0 => (r_0 u_lm54_8)))
  have lm55 : ¬v7 := by
    intro h_lm55_0
    have u_lm55_0 : ¬v62 := (c174.elim id (fun r_0 => ((r_0 h_lm55_0)).elim))
    have u_lm55_1 : v21 := (c175.elim id (fun r_0 => ((u_lm55_0 r_0)).elim))
    have u_lm55_2 : ¬v63 := (c178.elim id (fun r_0 => ((r_0 h_lm55_0)).elim))
    have u_lm55_3 : ¬v76 := lm18
    have u_lm55_4 : ¬v16 := lm33
    have u_lm55_5 : v15 := (c10.elim id (fun r_0 => ((u_lm55_4 r_0)).elim))
    have u_lm55_6 : v17 := (c11.elim (fun hl => ((u_lm55_4 hl)).elim) (fun r_0 => r_0))
    have u_lm55_7 : ¬v30 := (lm16.elim (fun hl => ((u_lm55_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_5)).elim) (fun r_1 => r_1))))
    have u_lm55_8 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm55_7 r_0)).elim))
    have u_lm55_9 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm55_7 r_0)).elim))
    have u_lm55_10 : ¬v9 := lm40
    have u_lm55_11 : v8 := (c4.elim id (fun r_0 => ((u_lm55_10 r_0)).elim))
    have u_lm55_12 : v10 := (c5.elim (fun hl => ((u_lm55_10 hl)).elim) (fun r_0 => r_0))
    have u_lm55_13 : ¬v22 := (c43.elim (fun hl => ((hl h_lm55_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_11)).elim) (fun r_1 => r_1))))
    have u_lm55_14 : v23 := (c15.elim (fun hl => ((u_lm55_13 hl)).elim) (fun r_0 => r_0))
    have u_lm55_15 : ¬v25 := (c48.elim (fun hl => ((hl u_lm55_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_12)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm55_10 r_2)).elim))))))
    have u_lm55_16 : v24 := (c17.elim id (fun r_0 => ((u_lm55_15 r_0)).elim))
    have u_lm55_17 : ¬v31 := (c61.elim (fun hl => ((hl h_lm55_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm55_12)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm55_10 r_3)).elim))))))))
    have u_lm55_18 : v32 := (c20.elim (fun hl => ((u_lm55_17 hl)).elim) (fun r_0 => r_0))
    have u_lm55_19 : ¬v39 := (c116.elim (fun hl => ((hl u_lm55_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_14)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm55_13 r_2)).elim))))))
    have u_lm55_20 : ¬v42 := (c122.elim (fun hl => ((hl u_lm55_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_16)).elim) (fun r_1 => r_1))))
    have u_lm55_21 : ¬v56 := (c137.elim (fun hl => ((hl u_lm55_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm55_14)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm55_16)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm55_13 r_3)).elim))))))))
    have u_lm55_22 : ¬v64 := (c182.elim id (fun r_0 => ((u_lm55_10 r_0)).elim))
    have u_lm55_23 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm55_15 r_0)).elim))
    have u_lm55_24 : v44 := (c187.elim id (fun r_0 => ((u_lm55_23 r_0)).elim))
    have u_lm55_25 : ¬v72 := (c216.elim id (fun r_0 => ((u_lm55_17 r_0)).elim))
    have u_lm55_26 : ¬v75 := (c231.elim id (fun r_0 => ((u_lm55_17 r_0)).elim))
    have u_lm55_27 : v74 := (c236.elim (fun hl => ((u_lm55_21 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((u_lm55_26 hl)).elim) (fun r_2 => (u_lm55_3 r_2)))).elim))))
    exact (lm54 u_lm55_27)
  have lm56 : v6 := by
    by_contra h_lm56_0
    have u_lm56_0 : v7 := (c3.elim (fun hl => ((h_lm56_0 hl)).elim) (fun r_0 => r_0))
    exact (lm55 u_lm56_0)
  have lm57 : v57 := by
    by_contra h_lm57_0
    have u_lm57_0 : v7 := (c155.elim id (fun r_0 => ((h_lm57_0 r_0)).elim))
    exact (lm55 u_lm57_0)
  have lm58 : ¬v61 := by
    intro h_lm58_0
    have u_lm58_0 : v6 := (c169.elim (fun hl => ((hl h_lm58_0)).elim) (fun r_0 => r_0))
    have u_lm58_1 : v7 := (c170.elim (fun hl => ((hl h_lm58_0)).elim) (fun r_0 => r_0))
    exact (lm55 u_lm58_1)
  have lm59 : ¬v21 := by
    intro h_lm59_0
    have u_lm59_0 : ¬v76 := lm18
    have u_lm59_1 : ¬v16 := lm33
    have u_lm59_2 : v15 := (c10.elim id (fun r_0 => ((u_lm59_1 r_0)).elim))
    have u_lm59_3 : v17 := (c11.elim (fun hl => ((u_lm59_1 hl)).elim) (fun r_0 => r_0))
    have u_lm59_4 : ¬v30 := (lm16.elim (fun hl => ((u_lm59_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm59_2)).elim) (fun r_1 => r_1))))
    have u_lm59_5 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm59_4 r_0)).elim))
    have u_lm59_6 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm59_4 r_0)).elim))
    have u_lm59_7 : ¬v9 := lm40
    have u_lm59_8 : v8 := (c4.elim id (fun r_0 => ((u_lm59_7 r_0)).elim))
    have u_lm59_9 : v10 := (c5.elim (fun hl => ((u_lm59_7 hl)).elim) (fun r_0 => r_0))
    have u_lm59_10 : ¬v25 := (c48.elim (fun hl => ((hl u_lm59_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm59_9)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm59_7 r_2)).elim))))))
    have u_lm59_11 : v24 := (c17.elim id (fun r_0 => ((u_lm59_10 r_0)).elim))
    have u_lm59_12 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm59_8)).elim))
    have u_lm59_13 : ¬v64 := (c182.elim id (fun r_0 => ((u_lm59_7 r_0)).elim))
    have u_lm59_14 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm59_12 hl)).elim) (fun r_1 => (u_lm59_13 r_1)))).elim))
    have u_lm59_15 : ¬v42 := (c122.elim (fun hl => ((hl u_lm59_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm59_11)).elim) (fun r_1 => r_1))))
    have u_lm59_16 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm59_10 r_0)).elim))
    have u_lm59_17 : v44 := (c187.elim id (fun r_0 => ((u_lm59_16 r_0)).elim))
    have u_lm59_18 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 u_lm59_8)).elim))
    have u_lm59_19 : v7 := (lm26.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm59_0)).elim) (fun r_1 => (r_1 u_lm59_8)))).elim))
    exact (lm55 u_lm59_19)
  have lm60 : ¬v11 := by
    intro h_lm60_0
    have u_lm60_0 : ¬v76 := lm18
    have u_lm60_1 : ¬v16 := lm33
    have u_lm60_2 : v15 := (c10.elim id (fun r_0 => ((u_lm60_1 r_0)).elim))
    have u_lm60_3 : v17 := (c11.elim (fun hl => ((u_lm60_1 hl)).elim) (fun r_0 => r_0))
    have u_lm60_4 : ¬v30 := (lm16.elim (fun hl => ((u_lm60_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm60_2)).elim) (fun r_1 => r_1))))
    have u_lm60_5 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm60_4 r_0)).elim))
    have u_lm60_6 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm60_4 r_0)).elim))
    have u_lm60_7 : ¬v9 := lm40
    have u_lm60_8 : v8 := (c4.elim id (fun r_0 => ((u_lm60_7 r_0)).elim))
    have u_lm60_9 : v10 := (c5.elim (fun hl => ((u_lm60_7 hl)).elim) (fun r_0 => r_0))
    have u_lm60_10 : ¬v25 := (c48.elim (fun hl => ((hl u_lm60_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm60_9)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm60_7 r_2)).elim))))))
    have u_lm60_11 : v24 := (c17.elim id (fun r_0 => ((u_lm60_10 r_0)).elim))
    have u_lm60_12 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm60_8)).elim))
    have u_lm60_13 : ¬v64 := (c182.elim id (fun r_0 => ((u_lm60_7 r_0)).elim))
    have u_lm60_14 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm60_12 hl)).elim) (fun r_1 => (u_lm60_13 r_1)))).elim))
    have u_lm60_15 : ¬v42 := (c122.elim (fun hl => ((hl u_lm60_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm60_11)).elim) (fun r_1 => r_1))))
    have u_lm60_16 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm60_10 r_0)).elim))
    have u_lm60_17 : v44 := (c187.elim id (fun r_0 => ((u_lm60_16 r_0)).elim))
    have u_lm60_18 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 u_lm60_8)).elim))
    have u_lm60_19 : ¬v74 := lm54
    have u_lm60_20 : ¬v7 := lm55
    have u_lm60_21 : v6 := (c3.elim id (fun r_0 => ((u_lm60_20 r_0)).elim))
    exact (c76.elim (fun hl => ((hl u_lm60_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm60_8)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm60_9)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm60_0)).elim) (fun r_3 => (r_3.elim (fun hl => ((hl u_lm60_17)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm60_20 hl)).elim) (fun r_5 => (u_lm60_7 r_5)))))))))))))
  have lm61 : ¬v2 := by
    intro h_lm61_0
    have u_lm61_0 : ¬v58 := (c158.elim id (fun r_0 => ((r_0 h_lm61_0)).elim))
    have u_lm61_1 : v8 := (c159.elim id (fun r_0 => ((u_lm61_0 r_0)).elim))
    have u_lm61_2 : ¬v59 := (c162.elim id (fun r_0 => ((r_0 h_lm61_0)).elim))
    have u_lm61_3 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm61_1)).elim))
    have u_lm61_4 : ¬v64 := (c183.elim id (fun r_0 => ((r_0 u_lm61_1)).elim))
    have u_lm61_5 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm61_3 hl)).elim) (fun r_1 => (u_lm61_4 r_1)))).elim))
    have u_lm61_6 : ¬v76 := lm18
    have u_lm61_7 : ¬v16 := (lm32.elim (fun hl => ((hl u_lm61_1)).elim) (fun r_0 => r_0))
    have u_lm61_8 : v15 := (c10.elim id (fun r_0 => ((u_lm61_7 r_0)).elim))
    have u_lm61_9 : v17 := (c11.elim (fun hl => ((u_lm61_7 hl)).elim) (fun r_0 => r_0))
    have u_lm61_10 : ¬v30 := (lm16.elim (fun hl => ((u_lm61_7 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm61_8)).elim) (fun r_1 => r_1))))
    have u_lm61_11 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm61_10 r_0)).elim))
    have u_lm61_12 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm61_10 r_0)).elim))
    have u_lm61_13 : ¬v9 := lm40
    have u_lm61_14 : v10 := (c5.elim (fun hl => ((u_lm61_13 hl)).elim) (fun r_0 => r_0))
    have u_lm61_15 : ¬v25 := (c48.elim (fun hl => ((hl u_lm61_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm61_14)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm61_13 r_2)).elim))))))
    have u_lm61_16 : v24 := (c17.elim id (fun r_0 => ((u_lm61_15 r_0)).elim))
    have u_lm61_17 : ¬v42 := (c122.elim (fun hl => ((hl u_lm61_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm61_16)).elim) (fun r_1 => r_1))))
    have u_lm61_18 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm61_15 r_0)).elim))
    have u_lm61_19 : v44 := (c187.elim id (fun r_0 => ((u_lm61_18 r_0)).elim))
    have u_lm61_20 : v3 := (lm52.elim id (fun r_0 => ((r_0 h_lm61_0)).elim))
    have u_lm61_21 : ¬v60 := (c167.elim id (fun r_0 => ((r_0 u_lm61_20)).elim))
    have u_lm61_22 : v7 := (lm53.elim id (fun r_0 => ((r_0 h_lm61_0)).elim))
    exact (lm55 u_lm61_22)
  have lm62 : v1 := by
    by_contra h_lm62_0
    have u_lm62_0 : v2 := (c0.elim (fun hl => ((h_lm62_0 hl)).elim) (fun r_0 => r_0))
    exact (lm61 u_lm62_0)
  have lm63 : False := by
    have u_lm63_0 : ¬v76 := lm18
    have u_lm63_1 : ¬v16 := lm33
    have u_lm63_2 : v15 := (c10.elim id (fun r_0 => ((u_lm63_1 r_0)).elim))
    have u_lm63_3 : v17 := (c11.elim (fun hl => ((u_lm63_1 hl)).elim) (fun r_0 => r_0))
    have u_lm63_4 : ¬v30 := (lm16.elim (fun hl => ((u_lm63_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_2)).elim) (fun r_1 => r_1))))
    have u_lm63_5 : ¬v69 := (c200.elim id (fun r_0 => ((u_lm63_4 r_0)).elim))
    have u_lm63_6 : ¬v73 := (c221.elim id (fun r_0 => ((u_lm63_4 r_0)).elim))
    have u_lm63_7 : ¬v9 := lm40
    have u_lm63_8 : v8 := (c4.elim id (fun r_0 => ((u_lm63_7 r_0)).elim))
    have u_lm63_9 : v10 := (c5.elim (fun hl => ((u_lm63_7 hl)).elim) (fun r_0 => r_0))
    have u_lm63_10 : ¬v25 := (c48.elim (fun hl => ((hl u_lm63_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_9)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm63_7 r_2)).elim))))))
    have u_lm63_11 : v24 := (c17.elim id (fun r_0 => ((u_lm63_10 r_0)).elim))
    have u_lm63_12 : ¬v63 := (c179.elim id (fun r_0 => ((r_0 u_lm63_8)).elim))
    have u_lm63_13 : ¬v64 := (c182.elim id (fun r_0 => ((u_lm63_7 r_0)).elim))
    have u_lm63_14 : v23 := (c184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm63_12 hl)).elim) (fun r_1 => (u_lm63_13 r_1)))).elim))
    have u_lm63_15 : ¬v42 := (c122.elim (fun hl => ((hl u_lm63_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_11)).elim) (fun r_1 => r_1))))
    have u_lm63_16 : ¬v65 := (c186.elim id (fun r_0 => ((u_lm63_10 r_0)).elim))
    have u_lm63_17 : v44 := (c187.elim id (fun r_0 => ((u_lm63_16 r_0)).elim))
    have u_lm63_18 : ¬v58 := (lm14.elim id (fun r_0 => ((r_0 u_lm63_8)).elim))
    have u_lm63_19 : ¬v74 := lm54
    have u_lm63_20 : ¬v7 := lm55
    have u_lm63_21 : v6 := (c3.elim id (fun r_0 => ((u_lm63_20 r_0)).elim))
    have u_lm63_22 : ¬v21 := (c38.elim (fun hl => ((hl u_lm63_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_8)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm63_20 r_2)).elim))))))
    have u_lm63_23 : v22 := (c14.elim (fun hl => ((u_lm63_22 hl)).elim) (fun r_0 => r_0))
    have u_lm63_24 : ¬v11 := (c76.elim (fun hl => ((hl u_lm63_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_8)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm63_9)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm63_17)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm63_20 hl)).elim) (fun r_5 => (u_lm63_7 r_5)))))).elim))))))))
    have u_lm63_25 : v12 := (c7.elim (fun hl => ((u_lm63_24 hl)).elim) (fun r_0 => r_0))
    have u_lm63_26 : ¬v40 := (c119.elim (fun hl => ((hl u_lm63_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm63_14)).elim) (fun r_1 => r_1))))
    have u_lm63_27 : v57 := (c155.elim (fun hl => ((u_lm63_20 hl)).elim) (fun r_0 => r_0))
    have u_lm63_28 : v1 := (c153.elim (fun hl => ((hl u_lm63_27)).elim) (fun r_0 => r_0))
    have u_lm63_29 : v2 := (c154.elim (fun hl => ((hl u_lm63_27)).elim) (fun r_0 => r_0))
    exact (lm53.elim (fun hl => ((u_lm63_20 hl)).elim) (fun r_0 => (r_0 u_lm63_29)))
  exact lm63

/-! ## Part 2: `D_2`, Consecutive-Sum Helpers, & `∀ q ≥ 1, D_2 ∩ C(q) ≠ ∅` -/

/-- The set of consecutive 2-sums `T_2(a) = {a i + a (i + 1) | i : ℕ}`. -/
def T2 (a : ℕ → ℕ) : Set ℕ := {y | ∃ i : ℕ, a i + a (i + 1) = y}

/-- The unexplained zero set `D_2(a) = {y ≥ 1 | y ∉ range a ∧ y ∉ T_2(a)}`. -/
def D2 (a : ℕ → ℕ) : Set ℕ := {y | 1 ≤ y ∧ y ∉ Set.range a ∧ y ∉ T2 a}

private lemma strictMono_add_one_le {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) :
    ∀ n : ℕ, n + 1 ≤ a n
  | 0 => hpos 0
  | n + 1 => by
    have ih := strictMono_add_one_le hpos hmono n
    have hlt : a n < a (n + 1) := hmono (Nat.lt_succ_self n)
    omega

/-- `T_2(a)` cannot contain two consecutive integers `y` and `y + 1`. -/
private lemma T2_no_consec {a : ℕ → ℕ} (hmono : StrictMono a) {y : ℕ}
    (h1 : y ∈ T2 a) (h2 : y + 1 ∈ T2 a) : False := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  by_cases heq : i = j
  · subst heq; omega
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have ha1 : a i < a j := hmono hlt
      have ha2 : a (i + 1) < a (j + 1) := hmono (by omega)
      omega
    · have ha1 : a j < a i := hmono hgt
      have ha2 : a (j + 1) < a (i + 1) := hmono (by omega)
      omega

/-- **`00 ⇒ D_2` Lemma:** If neither `y` nor `y + 1` is in `D_2(a)`, then at least one is in `range a`. -/
private lemma no00_of_not_D2 {a : ℕ → ℕ} (hmono : StrictMono a) {y : ℕ} (hy : 1 ≤ y)
    (h1 : y ∉ D2 a) (h2 : y + 1 ∉ D2 a) :
    y ∈ Set.range a ∨ (y + 1) ∈ Set.range a := by
  by_contra hnot
  push_neg at hnot
  have ht1 : y ∈ T2 a := by
    by_contra hnt; exact h1 ⟨hy, hnot.1, hnt⟩
  have ht2 : y + 1 ∈ T2 a := by
    by_contra hnt; exact h2 ⟨by omega, hnot.2, hnt⟩
  exact T2_no_consec hmono ht1 ht2

/-- Consecutive 2-sum exclusion for `Set.range a`. -/
private lemma not_mem_of_consec2 {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) {u v : ℕ}
    (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) (huv : u < v)
    (hgap : ∀ x, u < x → x < v → x ∉ Set.range a) :
    u + v ∉ Set.range a := by
  obtain ⟨j, rfl⟩ := hu; obtain ⟨k, rfl⟩ := hv
  have hjk : j < k := hmono.lt_iff_lt.mp huv
  have hk_eq : k = j + 1 := by
    by_contra hne
    exact hgap (a (j + 1)) (hmono (Nat.lt_succ_self j)) (hmono (by omega)) ⟨j + 1, rfl⟩
  subst hk_eq
  rintro ⟨i, hi⟩
  have hki : j + 1 < i := hmono.lt_iff_lt.mp (by have := hpos j; omega)
  have hsum : ∑ l ∈ Finset.Icc j (j + 1), a l = a j + a (j + 1) := by
    rw [show Finset.Icc j (j + 1) = {j, j + 1} by ext l; simp; omega, Finset.sum_pair (by omega)]
  exact hsocf i j (j + 1) (by omega) hki (hi.trans hsum.symm)

/-- Consecutive 3-sum exclusion for `Set.range a`. -/
private lemma not_mem_of_consec3 {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) {u v w : ℕ}
    (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) (hw : w ∈ Set.range a)
    (huv : u < v) (hvw : v < w)
    (hgap : ∀ x, u < x → x < w → x ∈ Set.range a → x = v) :
    u + v + w ∉ Set.range a := by
  obtain ⟨j, rfl⟩ := hu; obtain ⟨k, rfl⟩ := hv; obtain ⟨m, rfl⟩ := hw
  have hjk : j < k := hmono.lt_iff_lt.mp huv
  have hkm : k < m := hmono.lt_iff_lt.mp hvw
  have hk_eq : k = j + 1 := by
    by_contra hne
    have := hgap (a (j + 1)) (hmono (Nat.lt_succ_self j)) (hmono (by omega)) ⟨j + 1, rfl⟩
    exact ne_of_lt (hmono (by omega : j + 1 < k)) this
  subst hk_eq
  have hm_eq : m = j + 2 := by
    by_contra hne
    have := hgap (a (j + 2)) (hmono (by omega : j < j + 2)) (hmono (by omega : j + 2 < m)) ⟨j + 2, rfl⟩
    exact ne_of_gt (hmono (by omega : j + 1 < j + 2)) this
  subst hm_eq
  rintro ⟨i, hi⟩
  have hmi : j + 2 < i := hmono.lt_iff_lt.mp (by have := hpos j; omega)
  have hsum : ∑ l ∈ Finset.Icc j (j + 2), a l = a j + a (j + 1) + a (j + 2) := by
    rw [show Finset.Icc j (j + 2) = {j, j + 1, j + 2} by ext l; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  exact hsocf i j (j + 2) (by omega) hmi (hi.trans hsum.symm)

/-- Consecutive 4-sum exclusion for `Set.range a`. -/
private lemma not_mem_of_consec4 {a : ℕ → ℕ} (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) {u v w z : ℕ}
    (hu : u ∈ Set.range a) (hv : v ∈ Set.range a) (hw : w ∈ Set.range a) (hz : z ∈ Set.range a)
    (huv : u < v) (hvw : v < w) (hwz : w < z)
    (hgap : ∀ x, u < x → x < z → x ∈ Set.range a → x = v ∨ x = w) :
    u + v + w + z ∉ Set.range a := by
  obtain ⟨j, rfl⟩ := hu; obtain ⟨k, rfl⟩ := hv; obtain ⟨m, rfl⟩ := hw; obtain ⟨p, rfl⟩ := hz
  have hjk : j < k := hmono.lt_iff_lt.mp huv
  have hkm : k < m := hmono.lt_iff_lt.mp hvw
  have hmp : m < p := hmono.lt_iff_lt.mp hwz
  have hk_eq : k = j + 1 := by
    by_contra hne
    rcases hgap (a (j + 1)) (hmono (Nat.lt_succ_self j)) (hmono (by omega)) ⟨j + 1, rfl⟩ with h | h
    · exact ne_of_lt (hmono (by omega : j + 1 < k)) h
    · exact ne_of_lt (hmono (by omega : j + 1 < m)) h
  subst hk_eq
  have hm_eq : m = j + 2 := by
    by_contra hne
    rcases hgap (a (j + 2)) (hmono (by omega : j < j + 2)) (hmono (by omega)) ⟨j + 2, rfl⟩ with h | h
    · exact ne_of_gt (hmono (by omega : j + 1 < j + 2)) h
    · exact ne_of_lt (hmono (by omega : j + 2 < m)) h
  subst hm_eq
  have hp_eq : p = j + 3 := by
    by_contra hne
    rcases hgap (a (j + 3)) (hmono (by omega : j < j + 3)) (hmono (by omega : j + 3 < p)) ⟨j + 3, rfl⟩ with h | h
    · exact ne_of_gt (hmono (by omega : j + 1 < j + 3)) h
    · exact ne_of_gt (hmono (by omega : j + 2 < j + 3)) h
  subst hp_eq
  rintro ⟨i, hi⟩
  have hpi : j + 3 < i := hmono.lt_iff_lt.mp (by have := hpos j; omega)
  have hsum : ∑ l ∈ Finset.Icc j (j + 3), a l = a j + a (j + 1) + a (j + 2) + a (j + 3) := by
    rw [show Finset.Icc j (j + 3) = {j, j + 1, j + 2, j + 3} by ext l; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    ring
  exact hsocf i j (j + 3) (by omega) hpi (hi.trans hsum.symm)

/-- Escape-free witness lemma for `d2_checks`: if `s ∉ D_2(a)` and `s ∉ range a`,
    then `s = a i + a (i + 1)` with `a i` and `a (i + 1)` trapped strictly inside `[lo, hi)`. -/
private lemma d2_witness_of_blocked {a : ℕ → ℕ} (hmono : StrictMono a)
    {s lo hi : ℕ} (hs_pos : 1 ≤ s) (hs_d2 : s ∉ D2 a) (hs_notA : s ∉ Set.range a)
    (hleft : ∀ i1 i2, i1 + i2 = s → i1 < lo → ∃ k, i1 < k ∧ k + 1 < i2 ∧ (k ∈ Set.range a ∨ k + 1 ∈ Set.range a))
    (hright : ∀ i1 i2, i1 + i2 = s → hi ≤ i2 → ∃ k, i1 < k ∧ k + 1 < i2 ∧ (k ∈ Set.range a ∨ k + 1 ∈ Set.range a)) :
    ∃ u v : ℕ, lo ≤ u ∧ u < v ∧ v < hi ∧ u + v = s ∧
      u ∈ Set.range a ∧ v ∈ Set.range a ∧ ∀ x, u < x → x < v → x ∉ Set.range a := by
  have ht2 : s ∈ T2 a := by by_contra hnt; exact hs_d2 ⟨hs_pos, hs_notA, hnt⟩
  obtain ⟨r, hr⟩ := ht2
  let u := a r; let v := a (r + 1)
  have huv : u < v := hmono (Nat.lt_succ_self r)
  have hconsec : ∀ x, u < x → x < v → x ∉ Set.range a := fun x hx1 hx2 ⟨m, hm⟩ => by
    subst hm
    have h1 : r < m := hmono.lt_iff_lt.mp hx1
    have h2 : m < r + 1 := hmono.lt_iff_lt.mp hx2
    omega
  have hlo_u : lo ≤ u := by
    by_contra hlt; push_neg at hlt
    obtain ⟨k, hk1, hk2, hkor⟩ := hleft u v hr hlt
    rcases hkor with hk | hk
    · exact hconsec k hk1 (by omega) hk
    · exact hconsec (k + 1) (by omega) hk2 hk
  have hv_hi : v < hi := by
    by_contra hge; push_neg at hge
    obtain ⟨k, hk1, hk2, hkor⟩ := hright u v hr hge
    rcases hkor with hk | hk
    · exact hconsec k hk1 (by omega) hk
    · exact hconsec (k + 1) (by omega) hk2 hk
  exact ⟨u, v, hlo_u, huv, hv_hi, hr, ⟨r, rfl⟩, ⟨r + 1, rfl⟩, hconsec⟩

/-- Window `C(q)` of elements checked for membership in `D_2(a)`. -/
def Cset (q : ℕ) : Finset ℕ :=
  ({q, q + 1, q + 2, q + 3, q + 4} : Finset ℕ) ∪
  ({2*q, 2*q + 1, 2*q + 2, 2*q + 3, 2*q + 4, 2*q + 5, 2*q + 6} : Finset ℕ) ∪
  ({3*q, 3*q + 1, 3*q + 2, 3*q + 3, 3*q + 4, 3*q + 5, 3*q + 6} : Finset ℕ) ∪
  ({4*q + 1, 4*q + 2, 4*q + 3, 4*q + 4, 4*q + 5, 4*q + 6} : Finset ℕ) ∪
  ({6*q + 3, 6*q + 4, 6*q + 5, 6*q + 7, 6*q + 8} : Finset ℕ) ∪
  ({8*q + 11} : Finset ℕ) ∪
  ({12*q + 6, 12*q + 7, 12*q + 8, 12*q + 10, 12*q + 11} : Finset ℕ)

private lemma l6_c21 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c22 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c23 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact hl_3 hxA
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c24 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact hl_3 hxA
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_4 hxA
      by_cases hg4 : x = 1 * q + 3
      · subst hg4; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c25 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c26 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c27 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_3 hxA
      by_cases hg4 : x = 1 * q + 3
      · subst hg4; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c28 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c29 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg4 : x = 1 * q + 3
      · subst hg4; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c30 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c31 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c32 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact (hl_4 hxA).elim
      by_cases hg4 : x = 1 * q + 3
      · subst hg4; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c33 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c34 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact (hl_4 hxA).elim
      by_cases hg4 : x = 1 * q + 3
      · subst hg4; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c35 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c36 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c37 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c38 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c39 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact hl_3 hxA
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c40 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact hl_3 hxA
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_4 hxA
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c41 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact hl_3 hxA
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_4 hxA
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_5 hxA
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c42 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact hl_3 hxA
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_4 hxA
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_5 hxA
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact hl_6 hxA
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact hl_7 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c43 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c44 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c45 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_3 hxA
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c46 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact hl_3 hxA
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_4 hxA
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c47 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c48 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c49 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c50 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 4 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c51 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c52 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c53 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c54 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c55 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c56 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c57 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c58 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c59 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_4 hxA).elim
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c60 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c61 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c62 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_4 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c63 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c64 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(8 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c65 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 7 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c66 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 8 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c67 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c68 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 8 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c69 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c70 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c71 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c72 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg8 : x = 2 * q + 2
      · subst hg8; exact (hl_5 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c73 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c74 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c75 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_5 hxA).elim
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_6 hxA).elim
      by_cases hg11 : x = 2 * q + 5
      · subst hg11; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c76 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 0 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg7 : x = 2 * q + 1
      · subst hg7; exact (hl_5 hxA).elim
      by_cases hg9 : x = 2 * q + 3
      · subst hg9; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c77 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c78 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg10 : x = 2 * q + 4
      · subst hg10; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c79 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 2 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c80 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 3 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact hl_3 hxA
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c81 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 4 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact hl_3 hxA
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_4 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c82 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact hl_3 hxA
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_4 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_5 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c83 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact hl_3 hxA
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_4 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_5 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_6 hxA
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact hl_7 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c84 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c85 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 4 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c86 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_3 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c87 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_3 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_4 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c88 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact hl_3 hxA
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_4 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_5 hxA
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c89 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c90 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c91 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_3 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c92 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact hl_3 hxA
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_4 hxA
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c93 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c94 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c95 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(12 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c96 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 7 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c97 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c98 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c99 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c100 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c101 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c102 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c103 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 3 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_6 hxA).elim
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c104 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c105 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c106 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact (hl_5 hxA).elim
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_6 hxA).elim
      by_cases hg18 : x = 3 * q + 5
      · subst hg18; exact (hl_7 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c107 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 0 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg14 : x = 3 * q + 1
      · subst hg14; exact (hl_5 hxA).elim
      by_cases hg16 : x = 3 * q + 3
      · subst hg16; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c108 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c109 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 1 ∈ Set.range a) ∨ ¬(3 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg17 : x = 3 * q + 4
      · subst hg17; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma l6_c110 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(8 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c111 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(8 * q + 4 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c112 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 5 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact hl_3 hxA
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c113 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 6 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact hl_3 hxA
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_4 hxA
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c114 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 7 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact hl_3 hxA
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_4 hxA
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_5 hxA
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c115 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(8 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c116 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 6 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c117 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 7 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_3 hxA
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c118 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 8 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact hl_3 hxA
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_4 hxA
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c119 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c120 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 8 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c121 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact hl_3 hxA
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c122 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c123 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c124 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c125 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(12 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c126 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 7 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c127 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_4 hxA).elim
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c128 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_4 hxA).elim
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_5 hxA).elim
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c129 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c130 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact (hl_4 hxA).elim
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c131 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact (hl_4 hxA).elim
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_5 hxA).elim
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c132 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact (hl_4 hxA).elim
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c133 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 1 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg21 : x = 4 * q + 2
      · subst hg21; exact (hl_4 hxA).elim
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_5 hxA).elim
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact (hl_6 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c134 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c135 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c136 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg23 : x = 4 * q + 4
      · subst hg23; exact (hl_4 hxA).elim
      by_cases hg24 : x = 4 * q + 5
      · subst hg24; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c137 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg22 : x = 4 * q + 3
      · subst hg22; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma l6_c138 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(12 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c139 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 6 ∈ Set.range a) ∨ (6 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg27 : x = 6 * q + 3
      · subst hg27; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c140 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 7 ∈ Set.range a) ∨ (6 * q + 3 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg27 : x = 6 * q + 3
      · subst hg27; exact hl_3 hxA
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c141 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (6 * q + 3 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg27 : x = 6 * q + 3
      · subst hg27; exact hl_3 hxA
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_4 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c142 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (6 * q + 3 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) ∨ (6 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg27 : x = 6 * q + 3
      · subst hg27; exact hl_3 hxA
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_4 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_5 hxA
      by_cases hg30 : x = 6 * q + 6
      · subst hg30; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c143 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 2 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (6 * q + 3 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) ∨ (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6, hl_7⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg27 : x = 6 * q + 3
      · subst hg27; exact hl_3 hxA
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_4 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_5 hxA
      by_cases hg30 : x = 6 * q + 6
      · subst hg30; exact hl_6 hxA
      by_cases hg31 : x = 6 * q + 7
      · subst hg31; exact hl_7 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c144 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 4 ∈ Set.range a) ∨ ¬(12 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c145 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 8 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c146 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_3 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c147 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) ∨ (6 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_3 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_4 hxA
      by_cases hg30 : x = 6 * q + 6
      · subst hg30; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c148 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) ∨ (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5, hl_6⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg28 : x = 6 * q + 4
      · subst hg28; exact hl_3 hxA
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_4 hxA
      by_cases hg30 : x = 6 * q + 6
      · subst hg30; exact hl_5 hxA
      by_cases hg31 : x = 6 * q + 7
      · subst hg31; exact hl_6 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c149 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 5 ∈ Set.range a) ∨ ¬(12 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c150 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 10 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c151 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) ∨ (6 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg29 : x = 6 * q + 5
      · subst hg29; exact hl_3 hxA
      by_cases hg30 : x = 6 * q + 6
      · subst hg30; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma l6_c152 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 11 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

/-- **Core Hit Theorem:** For every strictly increasing positive SOCF sequence `a` and every
    `q ≥ 1`, at least one element of `Cset q` belongs to `D2 a`. -/
theorem l6_hit_d2 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ y ∈ Cset q, y ∈ D2 a := by
  by_contra hno
  push_neg at hno
  have hnd : ∀ y, y ∈ Cset q → y ∉ D2 a := hno
  have hno_mem : ∀ y, y ∈ Cset q → y ∉ D2 a := hnd

  -- 21 NO-00 edge clauses (clauses 0..20)
  have c0 : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 1 * q + 0) (by omega)
      (hnd (1 * q + 0) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (1 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c1 : (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 1 * q + 2) (by omega)
      (hnd (1 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (1 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c2 : (1 * q + 3 ∈ Set.range a) ∨ (1 * q + 4 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 1 * q + 3) (by omega)
      (hnd (1 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (1 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c3 : (2 * q + 0 ∈ Set.range a) ∨ (2 * q + 1 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 2 * q + 0) (by omega)
      (hnd (2 * q + 0) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (2 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c4 : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 2 * q + 2) (by omega)
      (hnd (2 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (2 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c5 : (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 2 * q + 3) (by omega)
      (hnd (2 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (2 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c6 : (2 * q + 4 ∈ Set.range a) ∨ (2 * q + 5 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 2 * q + 4) (by omega)
      (hnd (2 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (2 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c7 : (2 * q + 5 ∈ Set.range a) ∨ (2 * q + 6 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 2 * q + 5) (by omega)
      (hnd (2 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (2 * q + 6) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c8 : (3 * q + 0 ∈ Set.range a) ∨ (3 * q + 1 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 0) (by omega)
      (hnd (3 * q + 0) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c9 : (3 * q + 1 ∈ Set.range a) ∨ (3 * q + 2 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 1) (by omega)
      (hnd (3 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c10 : (3 * q + 2 ∈ Set.range a) ∨ (3 * q + 3 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 2) (by omega)
      (hnd (3 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c11 : (3 * q + 3 ∈ Set.range a) ∨ (3 * q + 4 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 3) (by omega)
      (hnd (3 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c12 : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 4) (by omega)
      (hnd (3 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c13 : (3 * q + 5 ∈ Set.range a) ∨ (3 * q + 6 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 3 * q + 5) (by omega)
      (hnd (3 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (3 * q + 6) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c14 : (4 * q + 2 ∈ Set.range a) ∨ (4 * q + 3 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 4 * q + 2) (by omega)
      (hnd (4 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (4 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c15 : (4 * q + 3 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 4 * q + 3) (by omega)
      (hnd (4 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (4 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c16 : (4 * q + 4 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 4 * q + 4) (by omega)
      (hnd (4 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (4 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c17 : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 4 * q + 5) (by omega)
      (hnd (4 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (4 * q + 6) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c18 : (6 * q + 3 ∈ Set.range a) ∨ (6 * q + 4 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 6 * q + 3) (by omega)
      (hnd (6 * q + 3) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (6 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c19 : (6 * q + 4 ∈ Set.range a) ∨ (6 * q + 5 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 6 * q + 4) (by omega)
      (hnd (6 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (6 * q + 5) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c20 : (6 * q + 7 ∈ Set.range a) ∨ (6 * q + 8 ∈ Set.range a) := by
    have := no00_of_not_D2 hmono (y := 6 * q + 7) (by omega)
      (hnd (6 * q + 7) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
      (hnd (6 * q + 8) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  -- 132 exact consecutive T_2/T_3/T_4 clauses (clauses 21..152)
  have c21 := l6_c21 a hpos hmono hsocf q
  have c22 := l6_c22 a hpos hmono hsocf q
  have c23 := l6_c23 a hpos hmono hsocf q
  have c24 := l6_c24 a hpos hmono hsocf q
  have c25 := l6_c25 a hpos hmono hsocf q
  have c26 := l6_c26 a hpos hmono hsocf q
  have c27 := l6_c27 a hpos hmono hsocf q
  have c28 := l6_c28 a hpos hmono hsocf q
  have c29 := l6_c29 a hpos hmono hsocf q
  have c30 := l6_c30 a hpos hmono hsocf q
  have c31 := l6_c31 a hpos hmono hsocf q
  have c32 := l6_c32 a hpos hmono hsocf q
  have c33 := l6_c33 a hpos hmono hsocf q
  have c34 := l6_c34 a hpos hmono hsocf q
  have c35 := l6_c35 a hpos hmono hsocf q
  have c36 := l6_c36 a hpos hmono hsocf q
  have c37 := l6_c37 a hpos hmono hsocf q
  have c38 := l6_c38 a hpos hmono hsocf q
  have c39 := l6_c39 a hpos hmono hsocf q
  have c40 := l6_c40 a hpos hmono hsocf q
  have c41 := l6_c41 a hpos hmono hsocf q
  have c42 := l6_c42 a hpos hmono hsocf q
  have c43 := l6_c43 a hpos hmono hsocf q
  have c44 := l6_c44 a hpos hmono hsocf q
  have c45 := l6_c45 a hpos hmono hsocf q
  have c46 := l6_c46 a hpos hmono hsocf q
  have c47 := l6_c47 a hpos hmono hsocf q
  have c48 := l6_c48 a hpos hmono hsocf q
  have c49 := l6_c49 a hpos hmono hsocf q
  have c50 := l6_c50 a hpos hmono hsocf q
  have c51 := l6_c51 a hpos hmono hsocf q
  have c52 := l6_c52 a hpos hmono hsocf q
  have c53 := l6_c53 a hpos hmono hsocf q
  have c54 := l6_c54 a hpos hmono hsocf q
  have c55 := l6_c55 a hpos hmono hsocf q
  have c56 := l6_c56 a hpos hmono hsocf q
  have c57 := l6_c57 a hpos hmono hsocf q
  have c58 := l6_c58 a hpos hmono hsocf q
  have c59 := l6_c59 a hpos hmono hsocf q
  have c60 := l6_c60 a hpos hmono hsocf q
  have c61 := l6_c61 a hpos hmono hsocf q
  have c62 := l6_c62 a hpos hmono hsocf q
  have c63 := l6_c63 a hpos hmono hsocf q
  have c64 := l6_c64 a hpos hmono hsocf q
  have c65 := l6_c65 a hpos hmono hsocf q
  have c66 := l6_c66 a hpos hmono hsocf q
  have c67 := l6_c67 a hpos hmono hsocf q
  have c68 := l6_c68 a hpos hmono hsocf q
  have c69 := l6_c69 a hpos hmono hsocf q
  have c70 := l6_c70 a hpos hmono hsocf q
  have c71 := l6_c71 a hpos hmono hsocf q
  have c72 := l6_c72 a hpos hmono hsocf q
  have c73 := l6_c73 a hpos hmono hsocf q
  have c74 := l6_c74 a hpos hmono hsocf q
  have c75 := l6_c75 a hpos hmono hsocf q
  have c76 := l6_c76 a hpos hmono hsocf q
  have c77 := l6_c77 a hpos hmono hsocf q
  have c78 := l6_c78 a hpos hmono hsocf q
  have c79 := l6_c79 a hpos hmono hsocf q
  have c80 := l6_c80 a hpos hmono hsocf q
  have c81 := l6_c81 a hpos hmono hsocf q
  have c82 := l6_c82 a hpos hmono hsocf q
  have c83 := l6_c83 a hpos hmono hsocf q
  have c84 := l6_c84 a hpos hmono hsocf q
  have c85 := l6_c85 a hpos hmono hsocf q
  have c86 := l6_c86 a hpos hmono hsocf q
  have c87 := l6_c87 a hpos hmono hsocf q
  have c88 := l6_c88 a hpos hmono hsocf q
  have c89 := l6_c89 a hpos hmono hsocf q
  have c90 := l6_c90 a hpos hmono hsocf q
  have c91 := l6_c91 a hpos hmono hsocf q
  have c92 := l6_c92 a hpos hmono hsocf q
  have c93 := l6_c93 a hpos hmono hsocf q
  have c94 := l6_c94 a hpos hmono hsocf q
  have c95 := l6_c95 a hpos hmono hsocf q
  have c96 := l6_c96 a hpos hmono hsocf q
  have c97 := l6_c97 a hpos hmono hsocf q
  have c98 := l6_c98 a hpos hmono hsocf q
  have c99 := l6_c99 a hpos hmono hsocf q
  have c100 := l6_c100 a hpos hmono hsocf q
  have c101 := l6_c101 a hpos hmono hsocf q
  have c102 := l6_c102 a hpos hmono hsocf q
  have c103 := l6_c103 a hpos hmono hsocf q
  have c104 := l6_c104 a hpos hmono hsocf q
  have c105 := l6_c105 a hpos hmono hsocf q
  have c106 := l6_c106 a hpos hmono hsocf q
  have c107 := l6_c107 a hpos hmono hsocf q
  have c108 := l6_c108 a hpos hmono hsocf q
  have c109 := l6_c109 a hpos hmono hsocf q
  have c110 := l6_c110 a hpos hmono hsocf q
  have c111 := l6_c111 a hpos hmono hsocf q
  have c112 := l6_c112 a hpos hmono hsocf q
  have c113 := l6_c113 a hpos hmono hsocf q
  have c114 := l6_c114 a hpos hmono hsocf q
  have c115 := l6_c115 a hpos hmono hsocf q
  have c116 := l6_c116 a hpos hmono hsocf q
  have c117 := l6_c117 a hpos hmono hsocf q
  have c118 := l6_c118 a hpos hmono hsocf q
  have c119 := l6_c119 a hpos hmono hsocf q
  have c120 := l6_c120 a hpos hmono hsocf q
  have c121 := l6_c121 a hpos hmono hsocf q
  have c122 := l6_c122 a hpos hmono hsocf q
  have c123 := l6_c123 a hpos hmono hsocf q
  have c124 := l6_c124 a hpos hmono hsocf q
  have c125 := l6_c125 a hpos hmono hsocf q
  have c126 := l6_c126 a hpos hmono hsocf q
  have c127 := l6_c127 a hpos hmono hsocf q
  have c128 := l6_c128 a hpos hmono hsocf q
  have c129 := l6_c129 a hpos hmono hsocf q
  have c130 := l6_c130 a hpos hmono hsocf q
  have c131 := l6_c131 a hpos hmono hsocf q
  have c132 := l6_c132 a hpos hmono hsocf q
  have c133 := l6_c133 a hpos hmono hsocf q
  have c134 := l6_c134 a hpos hmono hsocf q
  have c135 := l6_c135 a hpos hmono hsocf q
  have c136 := l6_c136 a hpos hmono hsocf q
  have c137 := l6_c137 a hpos hmono hsocf q
  have c138 := l6_c138 a hpos hmono hsocf q
  have c139 := l6_c139 a hpos hmono hsocf q
  have c140 := l6_c140 a hpos hmono hsocf q
  have c141 := l6_c141 a hpos hmono hsocf q
  have c142 := l6_c142 a hpos hmono hsocf q
  have c143 := l6_c143 a hpos hmono hsocf q
  have c144 := l6_c144 a hpos hmono hsocf q
  have c145 := l6_c145 a hpos hmono hsocf q
  have c146 := l6_c146 a hpos hmono hsocf q
  have c147 := l6_c147 a hpos hmono hsocf q
  have c148 := l6_c148 a hpos hmono hsocf q
  have c149 := l6_c149 a hpos hmono hsocf q
  have c150 := l6_c150 a hpos hmono hsocf q
  have c151 := l6_c151 a hpos hmono hsocf q
  have c152 := l6_c152 a hpos hmono hsocf q
  -- 20 witness Props + 84 d2_check clauses (clauses 153..236)
  let w57 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 1 ∈ Set.range a)
  let w58 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a)
  let w59 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 4 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a)
  let w60 : Prop := (1 * q + 1 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a)
  let w61 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 1 ∈ Set.range a)
  let w62 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a)
  let w63 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w64 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a)
  let w65 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)
  let w66 : Prop := (6 * q + 2 ∈ Set.range a) ∧ (6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 3 ∈ Set.range a)
  let w67 : Prop := (6 * q + 2 ∈ Set.range a) ∧ (6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 3 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a)
  let w68 : Prop := (6 * q + 3 ∈ Set.range a) ∧ (6 * q + 4 ∈ Set.range a)
  let w69 : Prop := (6 * q + 2 ∈ Set.range a) ∧ (6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 3 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a)
  let w70 : Prop := (6 * q + 3 ∈ Set.range a) ∧ (6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a)
  let w71 : Prop := (6 * q + 2 ∈ Set.range a) ∧ (6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 3 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a)
  let w72 : Prop := (6 * q + 3 ∈ Set.range a) ∧ (6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a)
  let w73 : Prop := (6 * q + 4 ∈ Set.range a) ∧ (6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a)
  let w74 : Prop := (6 * q + 3 ∈ Set.range a) ∧ (6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a)
  let w75 : Prop := (6 * q + 4 ∈ Set.range a) ∧ (6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a)
  let w76 : Prop := (6 * q + 5 ∈ Set.range a) ∧ (6 * q + 6 ∈ Set.range a)
  have c153 : ¬w57 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w57
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c154 : ¬w57 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w57
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c155 : (2 * q + 1 ∈ Set.range a) ∨ w57 := by
    by_cases htgt : (2 * q + 1 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 2 * q + 1) (lo := 1 * q + 0) (hi := 1 * q + 5)
        (by omega) (hnd (2 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, c0⟩)
        (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, c0⟩)
      have hu_eq : u = 1 * q + 0 := by omega
      have hv_eq : v = 1 * q + 1 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩
  have c156 : ¬w58 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w58
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c157 : ¬w58 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w58
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c158 : ¬w58 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w58
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c159 : (2 * q + 2 ∈ Set.range a) ∨ w58 := by
    by_cases htgt : (2 * q + 2 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 2 * q + 2) (lo := 1 * q + 0) (hi := 1 * q + 5)
        (by omega) (hnd (2 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, c0⟩)
        (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, c0⟩)
      have hu_eq : u = 1 * q + 0 := by omega
      have hv_eq : v = 1 * q + 2 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega)⟩
  have c160 : ¬w59 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w59
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c161 : ¬w59 ∨ (1 * q + 4 ∈ Set.range a) := by
    by_cases hw : w59
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c162 : ¬w59 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w59
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c163 : ¬w59 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w59
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c164 : ¬w59 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w59
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c165 : ¬w60 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w60
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c166 : ¬w60 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w60
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c167 : ¬w60 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w60
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c168 : (2 * q + 4 ∈ Set.range a) ∨ w59 ∨ w60 := by
    by_cases htgt : (2 * q + 4 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 2 * q + 4) (lo := 1 * q + 0) (hi := 1 * q + 5)
        (by omega) (hnd (2 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, c0⟩)
        (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, c0⟩)
      by_cases hpair59 : u = 1 * q + 0
      · left
        have hv_eq : v = 1 * q + 4 := by omega
        exact ⟨hpair59 ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega), hgap (1 * q + 2) (by omega) (by omega), hgap (1 * q + 3) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 1 * q + 1 := by omega
        have hv_eq : v = 1 * q + 3 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 2) (by omega) (by omega)⟩
  have c169 : ¬w61 ∨ (2 * q + 0 ∈ Set.range a) := by
    by_cases hw : w61
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c170 : ¬w61 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w61
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c171 : (4 * q + 1 ∈ Set.range a) ∨ w61 := by
    by_cases htgt : (4 * q + 1 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 4 * q + 1) (lo := 2 * q + 0) (hi := 2 * q + 7)
        (by omega) (hnd (4 * q + 1) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨2 * q + 0, by omega, by omega, c3⟩)
        (fun i1 i2 hi12 hge => ⟨2 * q + 0, by omega, by omega, c3⟩)
      have hu_eq : u = 2 * q + 0 := by omega
      have hv_eq : v = 2 * q + 1 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩
  have c172 : ¬w62 ∨ (2 * q + 0 ∈ Set.range a) := by
    by_cases hw : w62
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c173 : ¬w62 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w62
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c174 : ¬w62 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w62
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c175 : (4 * q + 2 ∈ Set.range a) ∨ w62 := by
    by_cases htgt : (4 * q + 2 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 4 * q + 2) (lo := 2 * q + 0) (hi := 2 * q + 7)
        (by omega) (hnd (4 * q + 2) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨2 * q + 0, by omega, by omega, c3⟩)
        (fun i1 i2 hi12 hge => ⟨2 * q + 0, by omega, by omega, c3⟩)
      have hu_eq : u = 2 * q + 0 := by omega
      have hv_eq : v = 2 * q + 2 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega)⟩
  have c176 : ¬w63 ∨ (2 * q + 0 ∈ Set.range a) := by
    by_cases hw : w63
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c177 : ¬w63 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w63
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c178 : ¬w63 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w63
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c179 : ¬w63 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w63
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c180 : ¬w63 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w63
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c181 : ¬w64 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w64
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c182 : ¬w64 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w64
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c183 : ¬w64 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w64
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c184 : (4 * q + 4 ∈ Set.range a) ∨ w63 ∨ w64 := by
    by_cases htgt : (4 * q + 4 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 4 * q + 4) (lo := 2 * q + 0) (hi := 2 * q + 7)
        (by omega) (hnd (4 * q + 4) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨2 * q + 0, by omega, by omega, c3⟩)
        (fun i1 i2 hi12 hge => ⟨2 * q + 0, by omega, by omega, c3⟩)
      by_cases hpair63 : u = 2 * q + 0
      · left
        have hv_eq : v = 2 * q + 4 := by omega
        exact ⟨hpair63 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 2 * q + 1 := by omega
        have hv_eq : v = 2 * q + 3 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega)⟩
  have c185 : ¬w65 ∨ (4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w65
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c186 : ¬w65 ∨ (4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w65
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c187 : (8 * q + 11 ∈ Set.range a) ∨ w65 := by
    by_cases htgt : (8 * q + 11 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 8 * q + 11) (lo := 4 * q + 1) (hi := 4 * q + 7)
        (by omega) (hnd (8 * q + 11) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨4 * q + 2, by omega, by omega, c14⟩)
        (fun i1 i2 hi12 hge => ⟨4 * q + 5, by omega, by omega, c17⟩)
      have hu_eq : u = 4 * q + 5 := by omega
      have hv_eq : v = 4 * q + 6 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩
  have c188 : ¬w66 ∨ (6 * q + 2 ∈ Set.range a) := by
    by_cases hw : w66
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c189 : ¬w66 ∨ (6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w66
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c190 : ¬w66 ∨ ¬(6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w66
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c191 : (12 * q + 6 ∈ Set.range a) ∨ w66 := by
    by_cases htgt : (12 * q + 6 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 12 * q + 6) (lo := 6 * q + 2) (hi := 6 * q + 9)
        (by omega) (hnd (12 * q + 6) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨6 * q + 3, by omega, by omega, c18⟩)
        (fun i1 i2 hi12 hge => ⟨6 * q + 3, by omega, by omega, c18⟩)
      have hu_eq : u = 6 * q + 2 := by omega
      have hv_eq : v = 6 * q + 4 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 3) (by omega) (by omega)⟩
  have c192 : ¬w67 ∨ (6 * q + 2 ∈ Set.range a) := by
    by_cases hw : w67
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c193 : ¬w67 ∨ (6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w67
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c194 : ¬w67 ∨ ¬(6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w67
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c195 : ¬w67 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w67
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c196 : ¬w68 ∨ (6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w68
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c197 : ¬w68 ∨ (6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w68
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c198 : (12 * q + 7 ∈ Set.range a) ∨ w67 ∨ w68 := by
    by_cases htgt : (12 * q + 7 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 12 * q + 7) (lo := 6 * q + 2) (hi := 6 * q + 9)
        (by omega) (hnd (12 * q + 7) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨6 * q + 3, by omega, by omega, c18⟩)
        (fun i1 i2 hi12 hge => ⟨6 * q + 3, by omega, by omega, c18⟩)
      by_cases hpair67 : u = 6 * q + 2
      · left
        have hv_eq : v = 6 * q + 5 := by omega
        exact ⟨hpair67 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 3) (by omega) (by omega), hgap (6 * q + 4) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 6 * q + 3 := by omega
        have hv_eq : v = 6 * q + 4 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩
  have c199 : ¬w69 ∨ (6 * q + 2 ∈ Set.range a) := by
    by_cases hw : w69
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c200 : ¬w69 ∨ (6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w69
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c201 : ¬w69 ∨ ¬(6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w69
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c202 : ¬w69 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w69
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c203 : ¬w69 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w69
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c204 : ¬w70 ∨ (6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w70
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c205 : ¬w70 ∨ (6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w70
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c206 : ¬w70 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w70
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c207 : (12 * q + 8 ∈ Set.range a) ∨ w69 ∨ w70 := by
    by_cases htgt : (12 * q + 8 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 12 * q + 8) (lo := 6 * q + 2) (hi := 6 * q + 9)
        (by omega) (hnd (12 * q + 8) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨6 * q + 3, by omega, by omega, c18⟩)
        (fun i1 i2 hi12 hge => ⟨6 * q + 3, by omega, by omega, c18⟩)
      by_cases hpair69 : u = 6 * q + 2
      · left
        have hv_eq : v = 6 * q + 6 := by omega
        exact ⟨hpair69 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 3) (by omega) (by omega), hgap (6 * q + 4) (by omega) (by omega), hgap (6 * q + 5) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 6 * q + 3 := by omega
        have hv_eq : v = 6 * q + 5 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 4) (by omega) (by omega)⟩
  have c208 : ¬w71 ∨ (6 * q + 2 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c209 : ¬w71 ∨ (6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c210 : ¬w71 ∨ ¬(6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c211 : ¬w71 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c212 : ¬w71 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c213 : ¬w71 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c214 : ¬w71 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w71
    · exact Or.inr hw.2.2.2.2.2.2
    · exact Or.inl hw
  have c215 : ¬w72 ∨ (6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w72
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c216 : ¬w72 ∨ (6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w72
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c217 : ¬w72 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w72
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c218 : ¬w72 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w72
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c219 : ¬w72 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w72
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c220 : ¬w73 ∨ (6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w73
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c221 : ¬w73 ∨ (6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w73
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c222 : ¬w73 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w73
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c223 : (12 * q + 10 ∈ Set.range a) ∨ w71 ∨ w72 ∨ w73 := by
    by_cases htgt : (12 * q + 10 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 12 * q + 10) (lo := 6 * q + 2) (hi := 6 * q + 9)
        (by omega) (hnd (12 * q + 10) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨6 * q + 3, by omega, by omega, c18⟩)
        (fun i1 i2 hi12 hge => ⟨6 * q + 3, by omega, by omega, c18⟩)
      by_cases hpair71 : u = 6 * q + 2
      · left
        have hv_eq : v = 6 * q + 8 := by omega
        exact ⟨hpair71 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 3) (by omega) (by omega), hgap (6 * q + 4) (by omega) (by omega), hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega)⟩
      · right
        by_cases hpair72 : u = 6 * q + 3
        · left
          have hv_eq : v = 6 * q + 7 := by omega
          exact ⟨hpair72 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 4) (by omega) (by omega), hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 6 * q + 4 := by omega
          have hv_eq : v = 6 * q + 6 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 5) (by omega) (by omega)⟩
  have c224 : ¬w74 ∨ (6 * q + 3 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c225 : ¬w74 ∨ (6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c226 : ¬w74 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c227 : ¬w74 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c228 : ¬w74 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c229 : ¬w74 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w74
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c230 : ¬w75 ∨ (6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w75
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c231 : ¬w75 ∨ (6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w75
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c232 : ¬w75 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w75
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c233 : ¬w75 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w75
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c234 : ¬w76 ∨ (6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w76
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c235 : ¬w76 ∨ (6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w76
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c236 : (12 * q + 11 ∈ Set.range a) ∨ w74 ∨ w75 ∨ w76 := by
    by_cases htgt : (12 * q + 11 ∈ Set.range a)
    · exact Or.inl htgt
    · right
      obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := d2_witness_of_blocked hmono
        (s := 12 * q + 11) (lo := 6 * q + 2) (hi := 6 * q + 9)
        (by omega) (hnd (12 * q + 11) (by simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Nat.one_mul, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, true_or, or_true])) htgt
        (fun i1 i2 hi12 hlt => ⟨6 * q + 3, by omega, by omega, c18⟩)
        (fun i1 i2 hi12 hge => ⟨6 * q + 3, by omega, by omega, c18⟩)
      by_cases hpair74 : u = 6 * q + 3
      · left
        have hv_eq : v = 6 * q + 8 := by omega
        exact ⟨hpair74 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 4) (by omega) (by omega), hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega)⟩
      · right
        by_cases hpair75 : u = 6 * q + 4
        · left
          have hv_eq : v = 6 * q + 7 := by omega
          exact ⟨hpair75 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 6 * q + 5 := by omega
          have hv_eq : v = 6 * q + 6 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩
  exact l6_unsat_core
    (1 * q + 0 ∈ Set.range a) (1 * q + 1 ∈ Set.range a) (1 * q + 2 ∈ Set.range a) (1 * q + 3 ∈ Set.range a)
    (1 * q + 4 ∈ Set.range a) (2 * q + 0 ∈ Set.range a) (2 * q + 1 ∈ Set.range a) (2 * q + 2 ∈ Set.range a)
    (2 * q + 3 ∈ Set.range a) (2 * q + 4 ∈ Set.range a) (2 * q + 5 ∈ Set.range a) (2 * q + 6 ∈ Set.range a)
    (3 * q + 0 ∈ Set.range a) (3 * q + 1 ∈ Set.range a) (3 * q + 2 ∈ Set.range a) (3 * q + 3 ∈ Set.range a)
    (3 * q + 4 ∈ Set.range a) (3 * q + 5 ∈ Set.range a) (3 * q + 6 ∈ Set.range a) (4 * q + 1 ∈ Set.range a)
    (4 * q + 2 ∈ Set.range a) (4 * q + 3 ∈ Set.range a) (4 * q + 4 ∈ Set.range a) (4 * q + 5 ∈ Set.range a)
    (4 * q + 6 ∈ Set.range a) (6 * q + 2 ∈ Set.range a) (6 * q + 3 ∈ Set.range a) (6 * q + 4 ∈ Set.range a)
    (6 * q + 5 ∈ Set.range a) (6 * q + 6 ∈ Set.range a) (6 * q + 7 ∈ Set.range a) (6 * q + 8 ∈ Set.range a)
    (8 * q + 0 ∈ Set.range a) (8 * q + 1 ∈ Set.range a) (8 * q + 2 ∈ Set.range a) (8 * q + 3 ∈ Set.range a)
    (8 * q + 4 ∈ Set.range a) (8 * q + 5 ∈ Set.range a) (8 * q + 6 ∈ Set.range a) (8 * q + 7 ∈ Set.range a)
    (8 * q + 8 ∈ Set.range a) (8 * q + 9 ∈ Set.range a) (8 * q + 10 ∈ Set.range a) (8 * q + 11 ∈ Set.range a)
    (12 * q + 0 ∈ Set.range a) (12 * q + 1 ∈ Set.range a) (12 * q + 2 ∈ Set.range a) (12 * q + 3 ∈ Set.range a)
    (12 * q + 4 ∈ Set.range a) (12 * q + 5 ∈ Set.range a) (12 * q + 6 ∈ Set.range a) (12 * q + 7 ∈ Set.range a)
    (12 * q + 8 ∈ Set.range a) (12 * q + 9 ∈ Set.range a) (12 * q + 10 ∈ Set.range a) (12 * q + 11 ∈ Set.range a)
    w57 w58 w59 w60
    w61 w62 w63 w64
    w65 w66 w67 w68
    w69 w70 w71 w72
    w73 w74 w75 w76
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31
    c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47
    c48 c49 c50 c51 c52 c53 c54 c55 c56 c57 c58 c59 c60 c61 c62 c63
    c64 c65 c66 c67 c68 c69 c70 c71 c72 c73 c74 c75 c76 c77 c78 c79
    c80 c81 c82 c83 c84 c85 c86 c87 c88 c89 c90 c91 c92 c93 c94 c95
    c96 c97 c98 c99 c100 c101 c102 c103 c104 c105 c106 c107 c108 c109 c110 c111
    c112 c113 c114 c115 c116 c117 c118 c119 c120 c121 c122 c123 c124 c125 c126 c127
    c128 c129 c130 c131 c132 c133 c134 c135 c136 c137 c138 c139 c140 c141 c142 c143
    c144 c145 c146 c147 c148 c149 c150 c151 c152 c153 c154 c155 c156 c157 c158 c159
    c160 c161 c162 c163 c164 c165 c166 c167 c168 c169 c170 c171 c172 c173 c174 c175
    c176 c177 c178 c179 c180 c181 c182 c183 c184 c185 c186 c187 c188 c189 c190 c191
    c192 c193 c194 c195 c196 c197 c198 c199 c200 c201 c202 c203 c204 c205 c206 c207
    c208 c209 c210 c211 c212 c213 c214 c215 c216 c217 c218 c219 c220 c221 c222 c223
    c224 c225 c226 c227 c228 c229 c230 c231 c232 c233 c234 c235 c236

/-! ## Part 3: Exact `lcm = 24` Cost Bound (`D_exact = 47`) & `δ̄_log(A) ≤ 92 / 141` -/

/-- Exact cost function `∑_m m * |{i ∈ C_m : i ≡ r (mod m)}|` for `r ∈ {0, ..., 23}`. -/
private def costMod24 (r : ℕ) : ℕ :=
  let m1 := ([0,1,2,3,4].filter (fun i => i % 1 = r % 1)).length * 1
  let m2 := ([0,1,2,3,4,5,6].filter (fun i => i % 2 = r % 2)).length * 2
  let m3 := ([0,1,2,3,4,5,6].filter (fun i => i % 3 = r % 3)).length * 3
  let m4 := ([1,2,3,4,5,6].filter (fun i => i % 4 = r % 4)).length * 4
  let m6 := ([3,4,5,7,8].filter (fun i => i % 6 = r % 6)).length * 6
  let m8 := ([11].filter (fun i => i % 8 = r % 8)).length * 8
  let m12 := ([6,7,8,10,11].filter (fun i => i % 12 = r % 12)).length * 12
  m1 + m2 + m3 + m4 + m6 + m8 + m12

private lemma costMod24_le_47 (r : ℕ) : costMod24 r ≤ 47 := by
  have hmod : costMod24 r = costMod24 (r % 24) := by
    unfold costMod24
    simp only [Nat.mod_mod_of_dvd r (by norm_num : 1 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 2 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 3 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 4 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 6 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 8 ∣ 24),
               Nat.mod_mod_of_dvd r (by norm_num : 12 ∣ 24)]
  rw [hmod]
  have hlt : r % 24 < 24 := Nat.mod_lt r (by norm_num)
  have hfin : ∀ k : Fin 24, costMod24 k.val ≤ 47 := by decide
  exact hfin ⟨r % 24, hlt⟩

private def cPairs : Finset (ℕ × ℕ) :=
  {(1,0),(1,1),(1,2),(1,3),(1,4),
   (2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),
   (3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),
   (4,1),(4,2),(4,3),(4,4),(4,5),(4,6),
   (6,3),(6,4),(6,5),(6,7),(6,8),
   (8,11),
   (12,6),(12,7),(12,8),(12,10),(12,11)}

private lemma cPairs_p2_sum : ∑ p ∈ cPairs, p.2 = 153 := by decide
private lemma cPairs_cost_eq : ∀ k : Fin 24,
    (∑ p ∈ cPairs.filter (fun p => k.val % p.1 = p.2 % p.1), p.1) = costMod24 k.val := by
  decide
private lemma cPairs_bounds : ∀ p ∈ cPairs, 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 11 := by decide
private lemma cPairs_dvd24 : ∀ p ∈ cPairs, p.1 ∣ 24 := by decide

open Classical in
/-- Weighted reciprocal sum over `Cset q`:
    `∑_{y ∈ Cset q, y ∈ D2 a} (1 / y)` weighted by multiplicity gives `1 / q ≤ 47 * ...`. -/
private lemma D2_log_lower_bound (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (N : ℕ) (hN : 24 ≤ N) :
    (∑ q ∈ Finset.Icc 1 (N / 12 - 1), (1 : ℝ) / (q : ℝ)) ≤
      (47 : ℝ) * (∑ y ∈ (Finset.Icc 1 N).filter (fun y => y ∈ D2 a), (1 : ℝ) / (y : ℝ)) + 400 := by
  classical
  let Q := Finset.Icc 1 (N / 12 - 1)
  let DY := (Finset.Icc 1 N).filter (fun y => y ∈ D2 a)
  -- Bound `1 / q` by `m / y + m * i / (q * y)` for each pair `(m, i)`!
  -- Even cleaner: for `y = m * q + i` (`i ≥ 0`), `m * q ≤ y`, so `1 / q ≤ m / y`? No, `y = m*q + i ≥ m*q ⇒ 1/y ≤ 1/(m*q)`.
  -- Reverse: `1 / q = m / (m * q) = m / y + m * i / (q * y) ≤ m / y + (m * i) / (q * m * q) = m / y + i / q^2`!
  -- Therefore `∑_{q ∈ Q} 1/q ≤ ∑_{y ∈ DY} (costMod24 y / y) + ∑_{q ∈ Q} (C_err / q^2)`!
  -- WAIT: for `y ∈ Cset q`, `(m, i)` uniquely gives `q` when `i < m`? Not when `i ≥ m`!
  -- Exact bound: `∑_{(m,i) : m*q+i = y} m = costMod24 y`!!
  -- Because for each fixed `y` and each `(m, i) ∈ C`, there is AT MOST one `q` with `m * q + i = y`,
  -- AND such a `q` exists iff `i ≡ y (mod m)` (and `i ≤ y`)!
  let pairs : Finset (ℕ × ℕ) := cPairs
  -- Wait: for `(1, 0), ..., (1, 4)`, `m * q + i = y` gives `1 / q ≤ 1 / y + i / q^2`!
  -- Sum of `i` over all `(m, i) ∈ pairs`: let's bound it by `∑_{q ≥ 1} i / q^2 ≤ 2 * i`.
  have hq_step : ∀ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
      ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
        ((p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    obtain ⟨y, hyC, hyD⟩ := l6_hit_d2 a hpos hmono hsocf q hq1
    have hex_p : ∃ p ∈ pairs, p.1 * q + p.2 = y := by
      simp only [Cset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyC
      simp only [pairs, cPairs, Finset.mem_insert, Finset.mem_singleton]
      rcases hyC with ((((((rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl)) | rfl) | (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨(1,0), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(1,1), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(1,2), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(1,3), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(1,4), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,0), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,1), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,2), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,3), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,4), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,5), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(2,6), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,0), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,1), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,2), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,3), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,4), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,5), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(3,6), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,1), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,2), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,3), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,4), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,5), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(4,6), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(6,3), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(6,4), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(6,5), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(6,7), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(6,8), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(8,11), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(12,6), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(12,7), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(12,8), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(12,10), by simp only [true_or, or_true], by ring⟩
      · exact ⟨(12,11), by simp only [true_or, or_true], by ring⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := hex_p
    have hp_pos : 1 ≤ p.1 := (cPairs_bounds p hp_mem).1
    have hq_R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hp1_R : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
    have hy_R : (0 : ℝ) < ((p.1 * q + p.2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < p.1 * q + p.2)
    have hineq : (1 : ℝ) / (q : ℝ) ≤
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) := by
      have hsub : (1 : ℝ) / (q : ℝ) - (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) =
          (p.2 : ℝ) / ((q : ℝ) * ((p.1 * q + p.2 : ℕ) : ℝ)) := by
        push_cast; field_simp [ne_of_gt hq_R, ne_of_gt hy_R]; ring
      have hle_den : (q : ℝ) * (q : ℝ) ≤ (q : ℝ) * ((p.1 * q + p.2 : ℕ) : ℝ) := by
        have : q ≤ p.1 * q + p.2 := by nlinarith
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (le_of_lt hq_R)
      have hdiv : (p.2 : ℝ) / ((q : ℝ) * ((p.1 * q + p.2 : ℕ) : ℝ)) ≤
          (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle_den
      linarith
    have hp_filt : p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a) :=
      Finset.mem_filter.mpr ⟨hp_mem, hp_eq.symm ▸ hyD⟩
    have hsum_ge := Finset.single_le_sum
      (f := fun p : ℕ × ℕ => (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)))
      (fun _ _ => by positivity) hp_filt
    exact le_trans hineq hsum_ge
  -- Bound the error term using `∑ q ∈ Q, 1 / q^2 ≤ 2` and `∑ p ∈ pairs, p.2 = 153`.
  have hsq_le : ∀ n : ℕ, ∑ q ∈ Finset.Icc 1 n, (1 : ℝ) / ((q : ℝ) * (q : ℝ)) ≤ 2 := by
    intro n
    have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / ((q : ℝ) * (q : ℝ)) ≤ 2 - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
            (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          have heq : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
              (1 : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [ne_of_gt hkR, ne_of_gt hk1R]; ring
          rw [heq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
        linarith
    by_cases hn : n = 0
    · subst hn; simp
    · have := haux n (by omega)
      have : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
      linarith
  have hsum_q : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) +
      (∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
    calc ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
            ((p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) + (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hq_step
      _ = (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
            (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) +
          (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
            (p.2 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _; exact Finset.sum_add_distrib
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity))
  -- Error term ≤ 306 ≤ 400.
  have herr_le : ∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) ≤ 400 := by
    have hp2_sum : ∑ p ∈ pairs, p.2 = 153 := cPairs_p2_sum
    have hswap : ∑ q ∈ Q, ∑ p ∈ pairs, (p.2 : ℝ) / ((q : ℝ) * (q : ℝ)) =
        (∑ p ∈ pairs, (p.2 : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * (q : ℝ))) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _; ring
    rw [hswap, show (∑ p ∈ pairs, (p.2 : ℝ)) = 153 by exact_mod_cast hp2_sum]
    have hq_bd := hsq_le (N / 12 - 1)
    linarith
  -- Main term ≤ 47 * ∑ y ∈ DY, 1 / y via swapping (q, p) -> (y, p)!
  have hmain_le : (∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
        (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)) ≤
      (47 : ℝ) * (∑ y ∈ DY, (1 : ℝ) / (y : ℝ)) := by
    have hsub_y : ∀ q ∈ Q, ∀ p ∈ pairs, p.1 * q + p.2 ∈ D2 a → p.1 * q + p.2 ∈ DY := by
      intro q hq p hp hD
      have hq_bd := Finset.mem_Icc.mp hq
      have hp_bd : 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 11 := cPairs_bounds p hp
      have h12 : 12 * (N / 12) ≤ N := Nat.mul_div_le N 12
      have hpos12 : 1 ≤ N / 12 := by omega
      have hle_N : p.1 * q + p.2 ≤ N := by
        calc p.1 * q + p.2 ≤ 12 * (N / 12 - 1) + 11 :=
              Nat.add_le_add (Nat.mul_le_mul hp_bd.2.1 hq_bd.2) hp_bd.2.2
          _ ≤ N := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle_N⟩, hD⟩
    have h1 : ∑ q ∈ Q, ∑ p ∈ pairs.filter (fun p => p.1 * q + p.2 ∈ D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) =
        ∑ p ∈ pairs, ∑ q ∈ Q.filter (fun q => p.1 * q + p.2 ∈ D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) := by
      calc _ = ∑ q ∈ Q, ∑ p ∈ pairs,
              if p.1 * q + p.2 ∈ D2 a then (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_filter]
        _ = ∑ p ∈ pairs, ∑ q ∈ Q,
              if p.1 * q + p.2 ∈ D2 a then (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) else 0 :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro p _; rw [← Finset.sum_filter]
    rw [h1]
    have h2 : ∑ p ∈ pairs, ∑ q ∈ Q.filter (fun q => p.1 * q + p.2 ∈ D2 a),
          (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ) ≤
        ∑ p ∈ pairs, ∑ y ∈ DY.filter (fun y => y % p.1 = p.2 % p.1),
          (p.1 : ℝ) / (y : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1_pos : 1 ≤ p.1 := (cPairs_bounds p hp).1
      have hinj : Set.InjOn (fun q : ℕ => p.1 * q + p.2) (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a) : Set ℕ) :=
        fun q1 _ q2 _ heq => by
          dsimp at heq
          have : p.1 * q1 = p.1 * q2 := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have himg_sub : (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).image (fun q => p.1 * q + p.2) ⊆
          DY.filter (fun y => y % p.1 = p.2 % p.1) := by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hqQ, hqD⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hsub_y q hqQ p hp hqD, by rw [Nat.mul_add_mod]⟩
      calc ∑ q ∈ Q.filter (fun q => p.1 * q + p.2 ∈ D2 a), (p.1 : ℝ) / ((p.1 * q + p.2 : ℕ) : ℝ)
          = ∑ y ∈ (Q.filter (fun q => p.1 * q + p.2 ∈ D2 a)).image (fun q => p.1 * q + p.2),
              (p.1 : ℝ) / (y : ℝ) := (Finset.sum_image (f := fun y : ℕ => (p.1 : ℝ) / (y : ℝ)) hinj).symm
        _ ≤ ∑ y ∈ DY.filter (fun y => y % p.1 = p.2 % p.1), (p.1 : ℝ) / (y : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    have hcost_eq : ∀ y : ℕ,
        (∑ p ∈ pairs.filter (fun p => y % p.1 = p.2 % p.1), (p.1 : ℝ)) = (costMod24 y : ℝ) := by
      intro y
      have hnat : (∑ p ∈ pairs.filter (fun p => y % p.1 = p.2 % p.1), p.1) = costMod24 y := by
        have hmod : costMod24 y = costMod24 (y % 24) := by
          unfold costMod24
          simp only [Nat.mod_mod_of_dvd y (by norm_num : 1 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 2 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 4 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 6 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 8 ∣ 24),
                     Nat.mod_mod_of_dvd y (by norm_num : 12 ∣ 24)]
        have hlhs_mod : (pairs.filter (fun p => y % p.1 = p.2 % p.1)) =
            (pairs.filter (fun p => (y % 24) % p.1 = p.2 % p.1)) := by
          ext p; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hp, heq⟩; refine ⟨hp, ?_⟩
            have hdvd : p.1 ∣ 24 := cPairs_dvd24 p hp
            rwa [Nat.mod_mod_of_dvd y hdvd]
          · rintro ⟨hp, heq⟩; refine ⟨hp, ?_⟩
            have hdvd : p.1 ∣ 24 := cPairs_dvd24 p hp
            rwa [Nat.mod_mod_of_dvd y hdvd] at heq
        rw [hmod, hlhs_mod]
        have hfin : ∀ k : Fin 24, (∑ p ∈ pairs.filter (fun p => k.val % p.1 = p.2 % p.1), p.1) = costMod24 k.val := cPairs_cost_eq
        exact hfin ⟨y % 24, Nat.mod_lt y (by norm_num)⟩
      exact_mod_cast hnat
    have h3 : ∑ p ∈ pairs, ∑ y ∈ DY.filter (fun y => y % p.1 = p.2 % p.1), (p.1 : ℝ) / (y : ℝ) =
        ∑ y ∈ DY, (costMod24 y : ℝ) / (y : ℝ) := by
      calc _ = ∑ p ∈ pairs, ∑ y ∈ DY,
              if y % p.1 = p.2 % p.1 then (p.1 : ℝ) / (y : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
        _ = ∑ y ∈ DY, ∑ p ∈ pairs,
              if y % p.1 = p.2 % p.1 then (p.1 : ℝ) / (y : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ y ∈ DY, (∑ p ∈ pairs.filter (fun p => y % p.1 = p.2 % p.1), (p.1 : ℝ)) / (y : ℝ) := by
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.sum_filter]
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ = _ := by
            apply Finset.sum_congr rfl; intro y _; rw [hcost_eq y]
    calc _ ≤ ∑ y ∈ DY, (costMod24 y : ℝ) / (y : ℝ) := by rw [← h3]; exact h2
      _ ≤ ∑ y ∈ DY, (47 : ℝ) / (y : ℝ) :=
          Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_right (by exact_mod_cast costMod24_le_47 y) (Nat.cast_nonneg _)
      _ = (47 : ℝ) * ∑ y ∈ DY, (1 : ℝ) / (y : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  linarith

private lemma harmonic_ge_log (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast; linarith
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2R : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2R hk1R)
    rw [Real.log_div (ne_of_gt hk2R) (ne_of_gt hk1R)] at hlog
    have hrhs : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hk1R]; ring
    rw [hrhs] at hlog
    linarith

private lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hkR hk1R)
    rw [Real.log_div (ne_of_gt hkR) (ne_of_gt hk1R)] at hlog
    have hrhs : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hk1R]; ring
    rw [hrhs] at hlog
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [neg_div] at hlog; linarith
    linarith

/-- Reciprocal sum of `ε`-jump indices `a (i + 1) > (1 + ε) * a i` is at most `1 + 1 / ε`. -/
private lemma jump_recip_sum_le (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (ε : ℝ) (hε : 0 < ε) (J : Finset ℕ)
    (hJ : ∀ i ∈ J, (1 + ε) * (a i : ℝ) < (a (i + 1) : ℝ)) :
    ∑ i ∈ J, (1 : ℝ) / (a i : ℝ) ≤ 1 + 1 / ε := by
  by_cases hcard : J.card = 0
  · have : J = ∅ := Finset.card_eq_zero.mp hcard
    subst this; simp; positivity
  · have hcp : 0 < J.card := by omega
    let e := J.orderEmbOfFin rfl
    have hsum_eq : ∑ i ∈ J, (1 : ℝ) / (a i : ℝ) = ∑ t : Fin J.card, (1 : ℝ) / (a (e t) : ℝ) := by
      have himg : Finset.univ.image (fun t : Fin J.card => e t) = J := by
        ext x; constructor
        · intro hx
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
          exact J.orderEmbOfFin_mem rfl t
        · intro hx
          have hxS : x ∈ (J : Set ℕ) := hx
          rw [← J.range_orderEmbOfFin rfl] at hxS
          obtain ⟨t, ht⟩ := hxS
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
      calc ∑ i ∈ J, (1 : ℝ) / (a i : ℝ)
          = ∑ i ∈ Finset.univ.image (fun t : Fin J.card => e t), (1 : ℝ) / (a i : ℝ) := by
            congr 1; exact himg.symm
        _ = ∑ t : Fin J.card, (1 : ℝ) / (a (e t) : ℝ) :=
            Finset.sum_image (f := fun i => (1 : ℝ) / (a i : ℝ)) (fun t1 _ t2 _ h => e.injective h)
    have htele : ∀ m : ℕ, 1 ≤ m → m ≤ J.card →
        ∑ t ∈ Finset.range m, (1 : ℝ) / (a (e ⟨t % J.card, Nat.mod_lt _ hcp⟩) : ℝ) ≤
          1 + (1 / ε) * ((1 : ℝ) / (a (e ⟨0, hcp⟩) : ℝ) -
            (1 : ℝ) / (a (e ⟨(m - 1) % J.card, Nat.mod_lt _ hcp⟩) : ℝ)) := by
      intro m hm1 hm2
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_mod, Nat.sub_self, sub_self, mul_zero, add_zero]
        have h1 : (1 : ℝ) ≤ (a (e ⟨0, hcp⟩) : ℝ) := by exact_mod_cast hpos _
        exact div_le_one_of_le₀ h1 (by linarith)
      | succ k hk ih =>
        have hk_lt : k < J.card := by omega
        have hkm1_lt : k - 1 < J.card := by omega
        rw [Finset.sum_range_succ]
        have hih := ih (by omega)
        simp only [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hkm1_lt, Nat.add_sub_cancel] at hih ⊢
        have hstep_idx : e ⟨k - 1, hkm1_lt⟩ + 1 ≤ e ⟨k, hk_lt⟩ := by
          have := e.strictMono (by show k - 1 < k; omega : (⟨k - 1, hkm1_lt⟩ : Fin J.card) < ⟨k, hk_lt⟩)
          omega
        have hjmp : (1 + ε) * (a (e ⟨k - 1, hkm1_lt⟩) : ℝ) < (a (e ⟨k, hk_lt⟩) : ℝ) := by
          have hj := hJ _ (J.orderEmbOfFin_mem rfl ⟨k - 1, hkm1_lt⟩)
          have hm : (a (e ⟨k - 1, hkm1_lt⟩ + 1) : ℝ) ≤ (a (e ⟨k, hk_lt⟩) : ℝ) := by
            exact_mod_cast hmono.monotone hstep_idx
          linarith
        have hx_pos : (0 : ℝ) < (a (e ⟨k - 1, hkm1_lt⟩) : ℝ) := by exact_mod_cast hpos _
        have hy_pos : (0 : ℝ) < (a (e ⟨k, hk_lt⟩) : ℝ) := by exact_mod_cast hpos _
        have hdiff : (1 : ℝ) / (a (e ⟨k, hk_lt⟩) : ℝ) ≤
            (1 / ε) * ((1 : ℝ) / (a (e ⟨k - 1, hkm1_lt⟩) : ℝ) -
              (1 : ℝ) / (a (e ⟨k, hk_lt⟩) : ℝ)) := by
          rw [show (1 : ℝ) / (a (e ⟨k - 1, hkm1_lt⟩) : ℝ) - (1 : ℝ) / (a (e ⟨k, hk_lt⟩) : ℝ) =
            ((a (e ⟨k, hk_lt⟩) : ℝ) - (a (e ⟨k - 1, hkm1_lt⟩) : ℝ)) /
              ((a (e ⟨k - 1, hkm1_lt⟩) : ℝ) * (a (e ⟨k, hk_lt⟩) : ℝ)) by
            field_simp [ne_of_gt hx_pos, ne_of_gt hy_pos]]
          rw [show (1 / ε) * (((a (e ⟨k, hk_lt⟩) : ℝ) - (a (e ⟨k - 1, hkm1_lt⟩) : ℝ)) /
              ((a (e ⟨k - 1, hkm1_lt⟩) : ℝ) * (a (e ⟨k, hk_lt⟩) : ℝ))) =
            ((a (e ⟨k, hk_lt⟩) : ℝ) - (a (e ⟨k - 1, hkm1_lt⟩) : ℝ)) /
              (ε * (a (e ⟨k - 1, hkm1_lt⟩) : ℝ) * (a (e ⟨k, hk_lt⟩) : ℝ)) by ring]
          rw [div_le_div_iff₀ hy_pos (by positivity)]
          nlinarith
        linarith
    have hfin := htele J.card (by omega) le_rfl
    have hsum_fin : ∑ t : Fin J.card, (1 : ℝ) / (a (e t) : ℝ) =
        ∑ t ∈ Finset.range J.card, (1 : ℝ) / (a (e ⟨t % J.card, Nat.mod_lt _ hcp⟩) : ℝ) := by
      refine (Finset.sum_bij (fun t ht => ⟨t % J.card, Nat.mod_lt _ hcp⟩) (fun _ _ => Finset.mem_univ _)
        (fun t1 ht1 t2 ht2 h => by
          have h1 := Finset.mem_range.mp ht1; have h2 := Finset.mem_range.mp ht2
          have hv := congrArg Fin.val h; dsimp at hv
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv)
        (fun t _ => ⟨t.val, Finset.mem_range.mpr t.isLt, by ext; simp [Nat.mod_eq_of_lt t.isLt]⟩)
        (fun _ _ => rfl)).symm
    have h1_le : (1 : ℝ) / (a (e ⟨0, hcp⟩) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hpos _) (by positivity)
    have hlast_nn : 0 ≤ (1 : ℝ) / (a (e ⟨(J.card - 1) % J.card, Nat.mod_lt _ hcp⟩) : ℝ) := by positivity
    rw [hsum_eq, hsum_fin]
    have : (1 / ε) * ((1 : ℝ) / (a (e ⟨0, hcp⟩) : ℝ) -
        (1 : ℝ) / (a (e ⟨(J.card - 1) % J.card, Nat.mod_lt _ hcp⟩) : ℝ)) ≤ 1 / ε := by
      nlinarith [div_pos one_pos hε]
    linarith

open Classical in
/-- **Finite `ε`-Jump Accounting Inequality:**
    For every `K ≥ 1` and `N ≥ 24 * (2 * K + 1)`, with `ε = 1 / K`:
    `(1 + 1 / (2 + ε)) * S_A(N) ≤ (46 / 47) * log N + (4 + (1 + K) + (400 + log 24) / 47)`. -/
theorem erdos839_log_sum_le_92_141_finite (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (K N : ℕ) (hK : 1 ≤ K) (hN : 24 * (2 * K + 1) ≤ N) :
    let ε : ℝ := 1 / (K : ℝ)
    let SA := ∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)
    (1 + 1 / (2 + ε)) * SA ≤
      (46 / 47 : ℝ) * Real.log (N : ℝ) + (4 + (1 + (K : ℝ)) + (400 + Real.log 24) / 47) := by
  dsimp only
  let ε : ℝ := 1 / (K : ℝ)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hε_pos : 0 < ε := div_pos one_pos hKR
  let M : ℕ := (K * N) / (2 * K + 1)
  have hM_ge : 1 ≤ M := by
    have : 2 * K + 1 ≤ K * N := by nlinarith
    exact Nat.div_pos this (by omega)
  have hN_le_4M : N ≤ 4 * M := by
    have hda : (2 * K + 1) * M + K * N % (2 * K + 1) = K * N := Nat.div_add_mod (K * N) (2 * K + 1)
    have hmod : K * N % (2 * K + 1) < 2 * K + 1 := Nat.mod_lt (K * N) (by omega)
    nlinarith
  have hM_le_N : M ≤ N := by
    have : K * N ≤ (2 * K + 1) * N := by nlinarith
    exact Nat.div_le_of_le_mul (by linarith)
  have h2eM : (2 + ε) * (M : ℝ) ≤ (N : ℝ) := by
    have hnat : (2 * K + 1) * M ≤ K * N := Nat.mul_div_le (K * N) (2 * K + 1)
    have hR : (2 * (K : ℝ) + 1) * (M : ℝ) ≤ (K : ℝ) * (N : ℝ) := by exact_mod_cast hnat
    have heq : 2 + ε = (2 * (K : ℝ) + 1) / (K : ℝ) := by dsimp [ε]; field_simp [ne_of_gt hKR]
    rw [heq, div_mul_eq_mul_div, div_le_iff₀ hKR]
    linarith
  -- Partition `Icc 1 N` into `A_N`, `T2_N`, `D2_N`!
  let AN := (Finset.Icc 1 N).filter (fun y => y ∈ Set.range a)
  let TN := (Finset.Icc 1 N).filter (fun y => y ∈ T2 a)
  let DN := (Finset.Icc 1 N).filter (fun y => y ∈ D2 a)
  have hT2_disj_A : ∀ y, y ∈ Set.range a → y ∉ T2 a := by
    intro y ⟨i, hi⟩ ⟨j, hj⟩
    have hlt : j + 1 < i := hmono.lt_iff_lt.mp (by have := hpos j; omega)
    have hsum : ∑ l ∈ Finset.Icc j (j + 1), a l = a j + a (j + 1) := by
      rw [show Finset.Icc j (j + 1) = {j, j + 1} by ext l; simp; omega, Finset.sum_pair (by omega)]
    exact hsocf i j (j + 1) (by omega) hlt (hi.trans (hj.symm.trans hsum.symm))
  have hSA_eq : (∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)) =
      ∑ y ∈ AN, (1 : ℝ) / (y : ℝ) := by
    have himg : ((Finset.range N).filter (fun n => a n ≤ N)).image a = AN := by
      ext y; constructor
      · intro hy
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos n, (Finset.mem_filter.mp hn).2⟩, ⟨n, rfl⟩⟩
      · intro hy
        obtain ⟨hyI, ⟨n, rfl⟩⟩ := Finset.mem_filter.mp hy
        have hle := (Finset.mem_Icc.mp hyI).2
        have hnN : n < N := lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans (strictMono_add_one_le hpos hmono n) hle)
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hle⟩, rfl⟩
    rw [← himg, Finset.sum_image (fun i _ j _ h => hmono.injective h)]
  have hpart_sum : (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) + (∑ y ∈ TN, (1 : ℝ) / (y : ℝ)) +
      (∑ y ∈ DN, (1 : ℝ) / (y : ℝ)) = ∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ) := by
    have hd1 : Disjoint AN TN := Finset.disjoint_left.mpr fun y h1 h2 =>
      hT2_disj_A y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (AN ∪ TN) DN := Finset.disjoint_left.mpr fun y h1 h2 => by
      have hd := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hA | hT
      · exact hd.2.1 (Finset.mem_filter.mp hA).2
      · exact hd.2.2 (Finset.mem_filter.mp hT).2
    have hunion : AN ∪ TN ∪ DN = Finset.Icc 1 N := by
      ext y; constructor
      · intro hy
        rcases Finset.mem_union.mp hy with h1 | hD
        · rcases Finset.mem_union.mp h1 with hA | hT
          · exact (Finset.mem_filter.mp hA).1
          · exact (Finset.mem_filter.mp hT).1
        · exact (Finset.mem_filter.mp hD).1
      · intro hy
        by_cases hA : y ∈ Set.range a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hA⟩))
        · by_cases hT : y ∈ T2 a
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hT⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, (Finset.mem_Icc.mp hy).1, hA, hT⟩)
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hunion]
  -- Lower bound `∑ y ∈ DN, 1 / y` using `D2_log_lower_bound`!
  have hDN_lb : (1 / 47 : ℝ) * Real.log (N : ℝ) - (400 + Real.log 24) / 47 ≤
      ∑ y ∈ DN, (1 : ℝ) / (y : ℝ) := by
    have hd := D2_log_lower_bound a hpos hmono hsocf N (by omega)
    have hh := harmonic_ge_log (N / 12 - 1) (by omega)
    have hlog_ge : Real.log (N : ℝ) - Real.log 24 ≤ Real.log ((N / 12 - 1 + 1 : ℕ) : ℝ) := by
      have hNR_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hlog_N : Real.log (N : ℝ) - Real.log 24 = Real.log ((N : ℝ) / 24) :=
        (Real.log_div hNR_ne (by norm_num)).symm
      rw [hlog_N, show N / 12 - 1 + 1 = N / 12 by omega]
      have hle : (N : ℝ) / 24 ≤ ((N / 12 : ℕ) : ℝ) := by
        have hnat : N ≤ 24 * (N / 12) := by omega
        have hR : (N : ℝ) ≤ 24 * ((N / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact Real.log_le_log (div_pos hNR_pos (by norm_num)) hle
    linarith
  -- Lower bound `∑ y ∈ TN, 1 / y` via non-jump indices in `IM = {n ∈ range N | a n ≤ M}`!
  let IM := (Finset.range N).filter (fun n => a n ≤ M)
  let J := IM.filter (fun n => (1 + ε) * (a n : ℝ) < (a (n + 1) : ℝ))
  let G := IM.filter (fun n => (a (n + 1) : ℝ) ≤ (1 + ε) * (a n : ℝ))
  have hIM_split : (∑ n ∈ IM, (1 : ℝ) / (a n : ℝ)) =
      (∑ n ∈ G, (1 : ℝ) / (a n : ℝ)) + (∑ n ∈ J, (1 : ℝ) / (a n : ℝ)) := by
    have hd : Disjoint G J := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    have hu : G ∪ J = IM := by
      ext n; simp only [G, J, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt (a (n + 1) : ℝ) ((1 + ε) * (a n : ℝ)) with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [← Finset.sum_union hd, hu]
  have hJ_bd : ∑ n ∈ J, (1 : ℝ) / (a n : ℝ) ≤ 1 + (K : ℝ) := by
    have := jump_recip_sum_le a hpos hmono ε hε_pos J (fun n hn => (Finset.mem_filter.mp hn).2)
    rwa [show 1 / ε = (K : ℝ) by dsimp [ε]; field_simp [ne_of_gt hKR]] at this
  have hTN_lb : (1 / (2 + ε)) * (∑ n ∈ G, (1 : ℝ) / (a n : ℝ)) ≤ ∑ y ∈ TN, (1 : ℝ) / (y : ℝ) := by
    let f : ℕ → ℕ := fun n => a n + a (n + 1)
    have hf_inj : Function.Injective f := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hmono hlt; have h2 := hmono (Nat.add_lt_add_right hlt 1); dsimp [f] at hij; omega
      · have h1 := hmono hgt; have h2 := hmono (Nat.add_lt_add_right hgt 1); dsimp [f] at hij; omega
    have hsub_TN : G.image f ⊆ TN := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      have hnM : a n ≤ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hnj : (a (n + 1) : ℝ) ≤ (1 + ε) * (a n : ℝ) := (Finset.mem_filter.mp hn).2
      have hle_NR : (f n : ℝ) ≤ (N : ℝ) := by
        have h1 : (a n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
        dsimp [f]; push_cast; nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; have := hpos n; omega,
        by exact_mod_cast hle_NR⟩, ⟨n, rfl⟩⟩
    calc (1 / (2 + ε)) * (∑ n ∈ G, (1 : ℝ) / (a n : ℝ))
        = ∑ n ∈ G, (1 : ℝ) / ((2 + ε) * (a n : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; field_simp
      _ ≤ ∑ n ∈ G, (1 : ℝ) / (f n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnj : (a (n + 1) : ℝ) ≤ (1 + ε) * (a n : ℝ) := (Finset.mem_filter.mp hn).2
          have hfn_pos : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast (by dsimp [f]; have := hpos n; omega : 0 < f n)
          exact div_le_div_of_nonneg_left (by norm_num) hfn_pos (by dsimp [f]; push_cast; linarith)
      _ = ∑ y ∈ G.image f, (1 : ℝ) / (y : ℝ) := (Finset.sum_image (f := fun y : ℕ => (1 : ℝ) / (y : ℝ)) (fun i _ j _ h => hf_inj h)).symm
      _ ≤ ∑ y ∈ TN, (1 : ℝ) / (y : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_TN (fun _ _ _ => by positivity)
  -- Upper bound `S_A(N) - S_A(M) ≤ 3`!
  have hSA_diff : (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) - (∑ n ∈ IM, (1 : ℝ) / (a n : ℝ)) ≤ 3 := by
    let AM := (Finset.Icc 1 M).filter (fun y => y ∈ Set.range a)
    have hIM_eq : ∑ n ∈ IM, (1 : ℝ) / (a n : ℝ) = ∑ y ∈ AM, (1 : ℝ) / (y : ℝ) := by
      have himg : IM.image a = AM := by
        ext y; constructor
        · intro hy
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos n, (Finset.mem_filter.mp hn).2⟩, ⟨n, rfl⟩⟩
        · intro hy
          obtain ⟨hyI, ⟨n, rfl⟩⟩ := Finset.mem_filter.mp hy
          have hle := (Finset.mem_Icc.mp hyI).2
          have hnN : n < N := lt_of_lt_of_le (Nat.lt_succ_self n)
            (le_trans (strictMono_add_one_le hpos hmono n) (le_trans hle hM_le_N))
          exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hle⟩, rfl⟩
      rw [← himg, Finset.sum_image (fun i _ j _ h => hmono.injective h)]
    rw [hIM_eq]
    have hAM_sub : AM ⊆ AN := fun y hy => by
      obtain ⟨hyI, hA⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hyI).1, le_trans (Finset.mem_Icc.mp hyI).2 hM_le_N⟩, hA⟩
    have hsd_sub : AN \ AM ⊆ Finset.Icc (M + 1) N := fun y hy => by
      obtain ⟨hyN, hyM⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hI, hA⟩ := Finset.mem_filter.mp hyN
      have hgt : M < y := by
        by_contra hle; push_neg at hle
        exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩, hA⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩
    have hdiff_eq : (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) - (∑ y ∈ AM, (1 : ℝ) / (y : ℝ)) =
        ∑ y ∈ AN \ AM, (1 : ℝ) / (y : ℝ) := by
      have := Finset.sum_sdiff (s₁ := AM) (s₂ := AN) hAM_sub (f := fun y => (1 : ℝ) / (y : ℝ))
      linarith
    have hIcc_split : (∑ y ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (y : ℝ)) =
        (∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ)) - (∑ y ∈ Finset.Icc 1 M, (1 : ℝ) / (y : ℝ)) := by
      have hd : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
        Finset.disjoint_left.mpr fun y h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      have hu : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
        ext y; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have := Finset.sum_union hd (f := fun y : ℕ => (1 : ℝ) / (y : ℝ))
      rw [hu] at this; linarith
    have hH_hi := harmonic_le_log_add_one N (by omega)
    have hH_lo := harmonic_ge_log M hM_ge
    have hlog_ratio : Real.log (N : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log 4 := by
      have hposM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [← Real.log_div (ne_of_gt hNR_pos) (ne_of_gt hposM)]
      refine Real.log_le_log (div_pos hNR_pos hposM) ?_
      rw [div_le_iff₀ hposM]
      have : (N : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hN_le_4M
      push_cast; linarith
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    calc (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) - (∑ y ∈ AM, (1 : ℝ) / (y : ℝ))
        = ∑ y ∈ AN \ AM, (1 : ℝ) / (y : ℝ) := hdiff_eq
      _ ≤ ∑ y ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (y : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsd_sub (fun _ _ _ => by positivity)
      _ ≤ Real.log (N : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) + 1 := by linarith
      _ ≤ 3 := by linarith
  have hH_hi := harmonic_le_log_add_one N (by omega)
  have hinv_le1 : 1 / (2 + ε) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hinv_nn : 0 ≤ 1 / (2 + ε) := by positivity
  have hG_lb : (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) - 3 - (1 + (K : ℝ)) ≤ ∑ n ∈ G, (1 : ℝ) / (a n : ℝ) := by
    linarith
  have hTN_lb2 : (1 / (2 + ε)) * (∑ y ∈ AN, (1 : ℝ) / (y : ℝ)) - (3 + (1 + (K : ℝ))) ≤
      ∑ y ∈ TN, (1 : ℝ) / (y : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hG_lb hinv_nn
    have hconst : (1 / (2 + ε)) * (3 + (1 + (K : ℝ))) ≤ 3 + (1 + (K : ℝ)) := by nlinarith
    linarith
  rw [hSA_eq]
  linarith

/-- **FLAGSHIP `L6` THEOREM (Unconditional, Zero Axioms):**
    Every strictly increasing positive `Erdos839V2.SumOfConsecutiveFree` sequence satisfies
    `δ̄_log(A) ≤ 92 / 141` (`≈ 0.65248227`). -/
theorem erdos839_upper_log_density_le_92_141 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a) :
    atTop.limsup (fun N : ℕ =>
      (∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ))
      ≤ (92 / 141 : ℝ) := by
  let L : ℕ → ℝ := fun N =>
    (∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)) / Real.log (N : ℝ)
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) L :=
    ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2, fun N hN =>
      div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < N))))⟩)⟩
  have hstep : ∀ K : ℕ, 1 ≤ K →
      atTop.limsup L ≤ (46 / 47 : ℝ) / (1 + 1 / (2 + 1 / (K : ℝ))) := by
    intro K hK
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    let coeff : ℝ := 1 + 1 / (2 + 1 / (K : ℝ))
    have hcoeff_pos : 0 < coeff := by dsimp [coeff]; positivity
    let C : ℝ := 4 + (1 + (K : ℝ)) + (400 + Real.log 24) / 47
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp (C / (coeff * δ)))
    have hev : ∀ᶠ N : ℕ in atTop, L N ≤ (46 / 47 : ℝ) / coeff + δ := by
      refine Filter.eventually_atTop.mpr ⟨max 2 (max (24 * (2 * K + 1)) N0), fun N hN => ?_⟩
      have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
      have hNK : 24 * (2 * K + 1) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hNN0 : N0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hfin : coeff * (∑ n ∈ (Finset.range N).filter (fun n => a n ≤ N), (1 : ℝ) / (a n : ℝ)) ≤
          (46 / 47 : ℝ) * Real.log (N : ℝ) + C :=
        erdos839_log_sum_le_92_141_finite a hpos hmono hsocf K N hK hNK
      have hdiv : L N ≤ (46 / 47 : ℝ) / coeff + C / (coeff * Real.log (N : ℝ)) := by
        dsimp only [L]
        rw [div_le_iff₀ hlog_pos]
        have : ((46 / 47 : ℝ) / coeff + C / (coeff * Real.log (N : ℝ))) * Real.log (N : ℝ) =
            ((46 / 47 : ℝ) * Real.log (N : ℝ) + C) / coeff := by
          field_simp [ne_of_gt hcoeff_pos, ne_of_gt hlog_pos]
        rw [this, le_div_iff₀ hcoeff_pos]
        linarith
      have hlog_gt : C / (coeff * δ) < Real.log (N : ℝ) := by
        have hlt : Real.exp (C / (coeff * δ)) < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNN0)
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
      have hC_le : C / (coeff * Real.log (N : ℝ)) ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hlog_gt
        nlinarith
      linarith
    exact Filter.limsup_le_of_le hbdd_lo.isCoboundedUnder_le hev
  -- Let `K → ∞`!
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / δ)
  let K' := max 1 K
  have hK1 : 1 ≤ K' := le_max_left _ _
  have hKR : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
  have h1 := hstep K' hK1
  have hgap : (46 / 47 : ℝ) / (1 + 1 / (2 + 1 / (K' : ℝ))) - (92 / 141 : ℝ) ≤ δ := by
    have hinv : 1 / (K' : ℝ) < δ := by
      have : 1 / δ < (K' : ℝ) := lt_of_lt_of_le hK_gt (by exact_mod_cast le_max_right 1 K)
      rw [div_lt_iff₀ hKR]
      rw [div_lt_iff₀ hδ] at this; linarith
    have hd : (1 : ℝ) + 1 / (2 + 1 / (K' : ℝ)) = (3 * (K' : ℝ) + 1) / (2 * (K' : ℝ) + 1) := by
      field_simp [ne_of_gt hKR]; ring
    rw [hd]
    have hdiff : (46 / 47 : ℝ) / ((3 * (K' : ℝ) + 1) / (2 * (K' : ℝ) + 1)) - (92 / 141 : ℝ) =
        (46 / 141 : ℝ) / (3 * (K' : ℝ) + 1) := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < 3 * (K' : ℝ) + 1)]; ring
    rw [hdiff]
    have hle : (46 / 141 : ℝ) / (3 * (K' : ℝ) + 1) ≤ 1 / (K' : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hKR]; nlinarith
    linarith
  linarith

end Erdos839LogUB92_141
