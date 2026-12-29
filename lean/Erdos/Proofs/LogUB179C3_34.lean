import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839LogUB64_99

/-!
# Campaign VI `L6` Core `c3_34` (Component of `δ̄_log(A) ≤ 179 / 279`)

Pure-`Prop` used-clause DRAT→Lean proof term — ZERO `decide` on SAT core, ZERO `native_decide`,
ZERO `set_option`, ZERO `sorry`, ZERO custom axioms.
-/

open Finset

namespace LogUB179C3_34

/-- Pairs `(m, i)` in core `c3_34`. -/
def cPairs_c3_34 : Finset (ℕ × ℕ) := {(1,0), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5), (4,6), (4,7), (4,8), (6,8), (6,9), (6,10), (8,11), (8,13), (12,20)}

private theorem unsat_core_c3_34 (v1 v2 v3 v4 v14 v15 v16 v17 v18 v29 v30 v31 v40 v41 v42 v43 v44 v45 v46 v55 v56 v57 v58 v59 v60 v72 v73 v74 v75 v76 v100 v103 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v131 v132 v133 v134 v135 v136 v137 v138 v139 v140 v141 v142 v143 v144 v145 : Prop)
    (c0 : v1 ∨ v2)
    (c1 : v3 ∨ v4)
    (c2 : v15 ∨ v16)
    (c3 : v29 ∨ v30)
    (c4 : v42 ∨ v43)
    (c5 : v58 ∨ v59)
    (c7 : ¬v1 ∨ ¬v3 ∨ ¬v15 ∨ v2)
    (c8 : ¬v1 ∨ ¬v4 ∨ ¬v16 ∨ v2 ∨ v3)
    (c17 : ¬v2 ∨ ¬v3 ∨ ¬v16)
    (c18 : ¬v2 ∨ ¬v4 ∨ ¬v17 ∨ v3)
    (c43 : ¬v1 ∨ ¬v2 ∨ ¬v4 ∨ ¬v29 ∨ v3)
    (c51 : ¬v1 ∨ ¬v3 ∨ ¬v4 ∨ ¬v30 ∨ v2)
    (c67 : ¬v2 ∨ ¬v3 ∨ ¬v4 ∨ ¬v31)
    (c112 : ¬v14 ∨ ¬v15 ∨ ¬v40)
    (c113 : ¬v14 ∨ ¬v16 ∨ ¬v41 ∨ v15)
    (c121 : ¬v15 ∨ ¬v16 ∨ ¬v42)
    (c122 : ¬v15 ∨ ¬v17 ∨ ¬v43 ∨ v16)
    (c128 : ¬v16 ∨ ¬v17 ∨ ¬v44)
    (c129 : ¬v16 ∨ ¬v18 ∨ ¬v45 ∨ v17)
    (c133 : ¬v17 ∨ ¬v18 ∨ ¬v46)
    (c162 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v55)
    (c163 : ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v56 ∨ v16)
    (c168 : ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v57 ∨ v15)
    (c175 : ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v59 ∨ v17)
    (c177 : ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v60 ∨ v16)
    (c303 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v72 ∨ v17)
    (c310 : ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v73 ∨ v16)
    (c334 : ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v18 ∨ ¬v74 ∨ v15)
    (c441 : ¬v29 ∨ ¬v30 ∨ ¬v58)
    (c727 : ¬v43 ∨ ¬v44 ∨ ¬v74)
    (c728 : ¬v43 ∨ ¬v45 ∨ ¬v75 ∨ v44)
    (c732 : ¬v44 ∨ ¬v45 ∨ ¬v76)
    (c918 : ¬v42 ∨ ¬v44 ∨ ¬v45 ∨ ¬v103 ∨ v43)
    (c981 : ¬v57 ∨ ¬v58 ∨ ¬v100)
    (c985 : ¬v58 ∨ ¬v60 ∨ ¬v103 ∨ v59)
    (c987 : ¬v105 ∨ v1)
    (c988 : ¬v105 ∨ v2)
    (c989 : v14 ∨ v105)
    (c990 : ¬v106 ∨ v1)
    (c991 : ¬v106 ∨ v3)
    (c992 : ¬v106 ∨ ¬v2)
    (c993 : v15 ∨ v106)
    (c994 : ¬v107 ∨ v1)
    (c996 : ¬v107 ∨ ¬v2)
    (c997 : ¬v107 ∨ ¬v3)
    (c998 : ¬v108 ∨ v2)
    (c999 : ¬v108 ∨ v3)
    (c1000 : v16 ∨ v107 ∨ v108)
    (c1001 : ¬v109 ∨ v1)
    (c1003 : ¬v109 ∨ ¬v2)
    (c1004 : ¬v109 ∨ ¬v3)
    (c1005 : ¬v109 ∨ ¬v4)
    (c1006 : ¬v110 ∨ v2)
    (c1007 : ¬v110 ∨ v4)
    (c1008 : ¬v110 ∨ ¬v3)
    (c1009 : v17 ∨ v109 ∨ v110)
    (c1010 : ¬v111 ∨ v1)
    (c1012 : ¬v111 ∨ ¬v2)
    (c1013 : ¬v111 ∨ ¬v3)
    (c1014 : ¬v111 ∨ ¬v4)
    (c1016 : ¬v112 ∨ v2)
    (c1018 : ¬v112 ∨ ¬v3)
    (c1019 : ¬v112 ∨ ¬v4)
    (c1020 : ¬v113 ∨ v3)
    (c1021 : ¬v113 ∨ v4)
    (c1022 : v18 ∨ v111 ∨ v112 ∨ v113)
    (c1025 : ¬v114 ∨ ¬v14)
    (c1026 : ¬v114 ∨ ¬v15)
    (c1028 : ¬v114 ∨ ¬v17)
    (c1031 : ¬v115 ∨ v18)
    (c1032 : ¬v115 ∨ ¬v15)
    (c1033 : ¬v115 ∨ ¬v16)
    (c1034 : ¬v115 ∨ ¬v17)
    (c1035 : ¬v116 ∨ v15)
    (c1036 : ¬v116 ∨ v17)
    (c1038 : v43 ∨ v114 ∨ v115 ∨ v116)
    (c1041 : ¬v117 ∨ ¬v14)
    (c1042 : ¬v117 ∨ ¬v15)
    (c1044 : ¬v117 ∨ ¬v17)
    (c1049 : ¬v118 ∨ ¬v15)
    (c1050 : ¬v118 ∨ ¬v16)
    (c1051 : ¬v118 ∨ ¬v17)
    (c1053 : ¬v119 ∨ v15)
    (c1054 : ¬v119 ∨ v18)
    (c1055 : ¬v119 ∨ ¬v16)
    (c1056 : ¬v119 ∨ ¬v17)
    (c1057 : ¬v120 ∨ v16)
    (c1058 : ¬v120 ∨ v17)
    (c1059 : v44 ∨ v117 ∨ v118 ∨ v119 ∨ v120)
    (c1062 : ¬v121 ∨ ¬v14)
    (c1063 : ¬v121 ∨ ¬v15)
    (c1065 : ¬v121 ∨ ¬v17)
    (c1071 : ¬v122 ∨ ¬v15)
    (c1072 : ¬v122 ∨ ¬v16)
    (c1073 : ¬v122 ∨ ¬v17)
    (c1076 : ¬v123 ∨ v15)
    (c1078 : ¬v123 ∨ ¬v16)
    (c1079 : ¬v123 ∨ ¬v17)
    (c1081 : ¬v124 ∨ v16)
    (c1082 : ¬v124 ∨ v18)
    (c1083 : ¬v124 ∨ ¬v17)
    (c1084 : v45 ∨ v121 ∨ v122 ∨ v123 ∨ v124)
    (c1090 : ¬v125 ∨ ¬v29)
    (c1091 : ¬v125 ∨ ¬v30)
    (c1098 : ¬v126 ∨ ¬v29)
    (c1099 : ¬v126 ∨ ¬v30)
    (c1104 : ¬v127 ∨ ¬v29)
    (c1105 : ¬v127 ∨ ¬v30)
    (c1107 : ¬v128 ∨ v30)
    (c1108 : ¬v128 ∨ ¬v29)
    (c1109 : v57 ∨ v125 ∨ v126 ∨ v127 ∨ v128)
    (c1115 : ¬v129 ∨ ¬v29)
    (c1116 : ¬v129 ∨ ¬v30)
    (c1125 : ¬v130 ∨ ¬v29)
    (c1126 : ¬v130 ∨ ¬v30)
    (c1133 : ¬v131 ∨ ¬v29)
    (c1134 : ¬v131 ∨ ¬v30)
    (c1139 : ¬v132 ∨ ¬v29)
    (c1140 : ¬v132 ∨ ¬v30)
    (c1142 : ¬v133 ∨ v29)
    (c1143 : ¬v133 ∨ v31)
    (c1145 : v59 ∨ v129 ∨ v130 ∨ v131 ∨ v132 ∨ v133)
    (c1153 : ¬v134 ∨ ¬v43)
    (c1154 : ¬v134 ∨ ¬v44)
    (c1155 : ¬v134 ∨ ¬v45)
    (c1164 : ¬v135 ∨ ¬v43)
    (c1165 : ¬v135 ∨ ¬v44)
    (c1166 : ¬v135 ∨ ¬v45)
    (c1169 : ¬v136 ∨ v46)
    (c1173 : ¬v136 ∨ ¬v43)
    (c1175 : ¬v136 ∨ ¬v45)
    (c1176 : ¬v137 ∨ v40)
    (c1180 : ¬v137 ∨ ¬v43)
    (c1181 : ¬v137 ∨ ¬v44)
    (c1182 : ¬v138 ∨ v41)
    (c1185 : ¬v138 ∨ ¬v43)
    (c1186 : ¬v139 ∨ v42)
    (c1188 : v72 ∨ v134 ∨ v135 ∨ v136 ∨ v137 ∨ v138 ∨ v139)
    (c1194 : ¬v140 ∨ ¬v43)
    (c1195 : ¬v140 ∨ ¬v44)
    (c1196 : ¬v140 ∨ ¬v45)
    (c1199 : ¬v141 ∨ v40)
    (c1203 : ¬v141 ∨ ¬v43)
    (c1205 : ¬v141 ∨ ¬v45)
    (c1207 : ¬v142 ∨ v41)
    (c1208 : ¬v142 ∨ v46)
    (c1210 : ¬v142 ∨ ¬v43)
    (c1212 : ¬v142 ∨ ¬v45)
    (c1215 : ¬v143 ∨ ¬v43)
    (c1216 : ¬v143 ∨ ¬v44)
    (c1218 : ¬v144 ∨ v44)
    (c1219 : v74 ∨ v140 ∨ v141 ∨ v142 ∨ v143 ∨ v144)
    (c1220 : ¬v145 ∨ v58)
    (c1221 : ¬v145 ∨ v60)
    (c1222 : ¬v145 ∨ ¬v59)
    (c1223 : v103 ∨ v145)
    : False := by
  have lm2 : v2 ∨ v17 ∨ ¬v15 := by
    by_cases hpos_0 : v2
    · exact Or.inl hpos_0
    · have h_lm2_0 : ¬v2 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v17
      · exact Or.inl hpos_1
      · have h_lm2_1 : ¬v17 := hpos_1
        refine Or.inr ?_
        intro h_lm2_2
        have u_lm2_0 : v1 := (c0.elim id (fun r_0 => ((h_lm2_0 r_0)).elim))
        have u_lm2_1 : ¬v3 := (c7.elim (fun hl => ((hl u_lm2_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl h_lm2_2)).elim) (fun r_2 => (h_lm2_0 r_2)))).elim))))
        have u_lm2_2 : v4 := (c1.elim (fun hl => ((u_lm2_1 hl)).elim) (fun r_0 => r_0))
        have u_lm2_3 : ¬v16 := (c8.elim (fun hl => ((hl u_lm2_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm2_2)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((h_lm2_0 hl)).elim) (fun r_3 => (u_lm2_1 r_3)))).elim))))))
        have u_lm2_4 : ¬v105 := (c988.elim id (fun r_0 => ((h_lm2_0 r_0)).elim))
        have u_lm2_5 : v14 := (c989.elim id (fun r_0 => ((u_lm2_4 r_0)).elim))
        have u_lm2_6 : ¬v40 := (c112.elim (fun hl => ((hl u_lm2_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm2_2)).elim) (fun r_1 => r_1))))
        have u_lm2_7 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm2_1 r_0)).elim))
        have u_lm2_8 : ¬v108 := (c998.elim id (fun r_0 => ((h_lm2_0 r_0)).elim))
        have u_lm2_9 : v107 := (c1000.elim (fun hl => ((u_lm2_3 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm2_8 r_1)).elim))))
        have u_lm2_10 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm2_2)).elim))
        have u_lm2_11 : ¬v110 := (c1006.elim id (fun r_0 => ((h_lm2_0 r_0)).elim))
        exact (c1009.elim (fun hl => ((h_lm2_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm2_10 hl)).elim) (fun r_1 => (u_lm2_11 r_1)))))
  have lm3 : v16 ∨ ¬v43 ∨ ¬v15 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm3_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v43
      · exact Or.inl hpos_1
      · have h_lm3_1 : v43 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm3_2
        have u_lm3_0 : ¬v17 := (c122.elim (fun hl => ((hl h_lm3_2)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl h_lm3_1)).elim) (fun r_2 => (h_lm3_0 r_2)))).elim))))
        have u_lm3_1 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_2 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_3 : ¬v116 := (c1036.elim id (fun r_0 => ((u_lm3_0 r_0)).elim))
        have u_lm3_4 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_5 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_6 : ¬v120 := (c1057.elim id (fun r_0 => ((h_lm3_0 r_0)).elim))
        have u_lm3_7 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_8 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 h_lm3_2)).elim))
        have u_lm3_9 : ¬v124 := (c1081.elim id (fun r_0 => ((h_lm3_0 r_0)).elim))
        have u_lm3_10 : ¬v134 := (c1153.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_11 : ¬v135 := (c1164.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_12 : ¬v136 := (c1173.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_13 : ¬v137 := (c1180.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_14 : ¬v138 := (c1185.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_15 : ¬v140 := (c1194.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_16 : ¬v141 := (c1203.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_17 : ¬v142 := (c1210.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_18 : ¬v143 := (c1215.elim id (fun r_0 => ((r_0 h_lm3_1)).elim))
        have u_lm3_19 : v2 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm3_0 hl)).elim) (fun r_1 => (r_1 h_lm3_2)))).elim))
        have u_lm3_20 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm3_19)).elim))
        have u_lm3_21 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm3_19)).elim))
        have u_lm3_22 : v108 := (c1000.elim (fun hl => ((h_lm3_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm3_21 hl)).elim) (fun r_1 => r_1))))
        have u_lm3_23 : v3 := (c999.elim (fun hl => ((hl u_lm3_22)).elim) (fun r_0 => r_0))
        have u_lm3_24 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm3_19)).elim))
        have u_lm3_25 : ¬v110 := (c1008.elim id (fun r_0 => ((r_0 u_lm3_23)).elim))
        exact (c1009.elim (fun hl => ((u_lm3_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm3_24 hl)).elim) (fun r_1 => (u_lm3_25 r_1)))))
  have lm4 : v29 ∨ v59 := by
    by_cases hpos_0 : v29
    · exact Or.inl hpos_0
    · have h_lm4_0 : ¬v29 := hpos_0
      refine Or.inr ?_
      by_contra h_lm4_1
      have u_lm4_0 : v30 := (c3.elim (fun hl => ((h_lm4_0 hl)).elim) (fun r_0 => r_0))
      have u_lm4_1 : v58 := (c5.elim id (fun r_0 => ((h_lm4_1 r_0)).elim))
      have u_lm4_2 : ¬v125 := (c1091.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_3 : ¬v126 := (c1099.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_4 : ¬v127 := (c1105.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_5 : ¬v129 := (c1116.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_6 : ¬v130 := (c1126.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_7 : ¬v131 := (c1134.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_8 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm4_0)).elim))
      have u_lm4_9 : ¬v133 := (c1142.elim id (fun r_0 => ((h_lm4_0 r_0)).elim))
      exact (c1145.elim (fun hl => ((h_lm4_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm4_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm4_6 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm4_7 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm4_8 hl)).elim) (fun r_4 => (u_lm4_9 r_4)))))))))))
  have lm5 : v3 ∨ ¬v2 ∨ ¬v29 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm5_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v2
      · exact Or.inl hpos_1
      · have h_lm5_1 : v2 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm5_2
        have u_lm5_0 : v4 := (c1.elim (fun hl => ((h_lm5_0 hl)).elim) (fun r_0 => r_0))
        have u_lm5_1 : ¬v17 := (c18.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm5_0 r_2)).elim))))))
        have u_lm5_2 : ¬v1 := (c43.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm5_0)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm5_2)).elim) (fun r_3 => (h_lm5_0 r_3)))))))).elim))
        have u_lm5_3 : ¬v105 := (c987.elim id (fun r_0 => ((u_lm5_2 r_0)).elim))
        have u_lm5_4 : v14 := (c989.elim id (fun r_0 => ((u_lm5_3 r_0)).elim))
        have u_lm5_5 : ¬v106 := (c990.elim id (fun r_0 => ((u_lm5_2 r_0)).elim))
        have u_lm5_6 : v15 := (c993.elim id (fun r_0 => ((u_lm5_5 r_0)).elim))
        have u_lm5_7 : ¬v40 := (c112.elim (fun hl => ((hl u_lm5_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_6)).elim) (fun r_1 => r_1))))
        have u_lm5_8 : ¬v107 := (c994.elim id (fun r_0 => ((u_lm5_2 r_0)).elim))
        have u_lm5_9 : ¬v108 := (c999.elim id (fun r_0 => ((h_lm5_0 r_0)).elim))
        have u_lm5_10 : v16 := (c1000.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_8 hl)).elim) (fun r_1 => (u_lm5_9 r_1)))).elim))
        have u_lm5_11 : ¬v42 := (c121.elim (fun hl => ((hl u_lm5_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_10)).elim) (fun r_1 => r_1))))
        have u_lm5_12 : v43 := (c4.elim (fun hl => ((u_lm5_11 hl)).elim) (fun r_0 => r_0))
        have u_lm5_13 : ¬v55 := (c162.elim (fun hl => ((hl u_lm5_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_6)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm5_10)).elim) (fun r_2 => r_2))))))
        have u_lm5_14 : ¬v109 := (c1001.elim id (fun r_0 => ((u_lm5_2 r_0)).elim))
        have u_lm5_15 : v110 := (c1009.elim (fun hl => ((u_lm5_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm5_14 hl)).elim) (fun r_1 => r_1))))
        have u_lm5_16 : ¬v111 := (c1010.elim id (fun r_0 => ((u_lm5_2 r_0)).elim))
        have u_lm5_17 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
        have u_lm5_18 : ¬v113 := (c1020.elim id (fun r_0 => ((h_lm5_0 r_0)).elim))
        have u_lm5_19 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_17 hl)).elim) (fun r_2 => (u_lm5_18 r_2)))))).elim))
        have u_lm5_20 : ¬v45 := (c129.elim (fun hl => ((hl u_lm5_10)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_19)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm5_1 r_2)).elim))))))
        have u_lm5_21 : ¬v59 := (c175.elim (fun hl => ((hl u_lm5_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_10)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm5_19)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm5_1 r_3)).elim))))))))
        have u_lm5_22 : v58 := (c5.elim id (fun r_0 => ((u_lm5_21 r_0)).elim))
        have u_lm5_23 : ¬v72 := (c303.elim (fun hl => ((hl u_lm5_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_6)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm5_10)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm5_19)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm5_1 r_4)).elim))))))))))
        have u_lm5_24 : ¬v30 := (c441.elim (fun hl => ((hl h_lm5_2)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm5_22)).elim))))
        have u_lm5_25 : ¬v114 := (c1025.elim id (fun r_0 => ((r_0 u_lm5_4)).elim))
        have u_lm5_26 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm5_6)).elim))
        have u_lm5_27 : ¬v116 := (c1036.elim id (fun r_0 => ((u_lm5_1 r_0)).elim))
        have u_lm5_28 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm5_4)).elim))
        have u_lm5_29 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm5_6)).elim))
        have u_lm5_30 : ¬v119 := (c1055.elim id (fun r_0 => ((r_0 u_lm5_10)).elim))
        have u_lm5_31 : ¬v120 := (c1058.elim id (fun r_0 => ((u_lm5_1 r_0)).elim))
        have u_lm5_32 : v44 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_28 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_29 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_30 hl)).elim) (fun r_3 => (u_lm5_31 r_3)))))))).elim))
        have u_lm5_33 : ¬v74 := (c727.elim (fun hl => ((hl u_lm5_12)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_32)).elim) (fun r_1 => r_1))))
        have u_lm5_34 : ¬v121 := (c1062.elim id (fun r_0 => ((r_0 u_lm5_4)).elim))
        have u_lm5_35 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm5_6)).elim))
        have u_lm5_36 : ¬v123 := (c1078.elim id (fun r_0 => ((r_0 u_lm5_10)).elim))
        have u_lm5_37 : v124 := (c1084.elim (fun hl => ((u_lm5_20 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm5_34 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_35 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_36 hl)).elim) (fun r_3 => r_3))))))))
        have u_lm5_38 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_39 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_40 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_41 : ¬v128 := (c1107.elim id (fun r_0 => ((u_lm5_24 r_0)).elim))
        have u_lm5_42 : v57 := (c1109.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm5_38 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_39 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_40 hl)).elim) (fun r_3 => (u_lm5_41 r_3)))))))).elim))
        have u_lm5_43 : ¬v100 := (c981.elim (fun hl => ((hl u_lm5_42)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_22)).elim) (fun r_1 => r_1))))
        have u_lm5_44 : ¬v129 := (c1115.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_45 : ¬v130 := (c1125.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_46 : ¬v131 := (c1133.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_47 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 h_lm5_2)).elim))
        have u_lm5_48 : v133 := (c1145.elim (fun hl => ((u_lm5_21 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm5_44 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_45 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_46 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm5_47 hl)).elim) (fun r_4 => r_4))))))))))
        have u_lm5_49 : v31 := (c1143.elim (fun hl => ((hl u_lm5_48)).elim) (fun r_0 => r_0))
        have u_lm5_50 : ¬v134 := (c1153.elim id (fun r_0 => ((r_0 u_lm5_12)).elim))
        have u_lm5_51 : ¬v135 := (c1164.elim id (fun r_0 => ((r_0 u_lm5_12)).elim))
        have u_lm5_52 : ¬v136 := (c1173.elim id (fun r_0 => ((r_0 u_lm5_12)).elim))
        have u_lm5_53 : ¬v137 := (c1176.elim id (fun r_0 => ((u_lm5_7 r_0)).elim))
        have u_lm5_54 : ¬v138 := (c1185.elim id (fun r_0 => ((r_0 u_lm5_12)).elim))
        have u_lm5_55 : ¬v139 := (c1186.elim id (fun r_0 => ((u_lm5_11 r_0)).elim))
        exact (c1188.elim (fun hl => ((u_lm5_23 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm5_50 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm5_51 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_52 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm5_53 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm5_54 hl)).elim) (fun r_5 => (u_lm5_55 r_5)))))))))))))
  have lm6 : ¬v2 ∨ ¬v145 := by
    by_cases hpos_0 : ¬v2
    · exact Or.inl hpos_0
    · have h_lm6_0 : v2 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm6_1
      have u_lm6_0 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_1 : v15 := (c993.elim id (fun r_0 => ((u_lm6_0 r_0)).elim))
      have u_lm6_2 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_3 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_4 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_5 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_6 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_7 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_8 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_9 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_10 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm6_1)).elim))
      have u_lm6_11 : v58 := (c1220.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_0 => r_0))
      have u_lm6_12 : v60 := (c1221.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_0 => r_0))
      have u_lm6_13 : ¬v59 := (c1222.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_0 => r_0))
      have u_lm6_14 : ¬v103 := (c985.elim (fun hl => ((hl u_lm6_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_12)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm6_13 r_2)).elim))))))
      have u_lm6_15 : v29 := (lm4.elim id (fun r_0 => ((u_lm6_13 r_0)).elim))
      have u_lm6_16 : ¬v30 := (c441.elim (fun hl => ((hl u_lm6_15)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm6_11)).elim))))
      have u_lm6_17 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_18 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_19 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_20 : ¬v128 := (c1107.elim id (fun r_0 => ((u_lm6_16 r_0)).elim))
      have u_lm6_21 : v57 := (c1109.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm6_17 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm6_18 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm6_19 hl)).elim) (fun r_3 => (u_lm6_20 r_3)))))))).elim))
      have u_lm6_22 : ¬v100 := (c981.elim (fun hl => ((hl u_lm6_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_11)).elim) (fun r_1 => r_1))))
      have u_lm6_23 : ¬v129 := (c1115.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_24 : ¬v130 := (c1125.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_25 : ¬v131 := (c1133.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_26 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm6_15)).elim))
      have u_lm6_27 : v133 := (c1145.elim (fun hl => ((u_lm6_13 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm6_23 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm6_24 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm6_25 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm6_26 hl)).elim) (fun r_4 => r_4))))))))))
      have u_lm6_28 : v31 := (c1143.elim (fun hl => ((hl u_lm6_27)).elim) (fun r_0 => r_0))
      have u_lm6_29 : v3 := (lm5.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_1 => (r_1 u_lm6_15)))).elim))
      have u_lm6_30 : ¬v16 := (c17.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_29)).elim) (fun r_1 => r_1))))
      have u_lm6_31 : ¬v4 := (c67.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_29)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm6_28)).elim))))))
      have u_lm6_32 : v108 := (c1000.elim (fun hl => ((u_lm6_30 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm6_2 hl)).elim) (fun r_1 => r_1))))
      have u_lm6_33 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm6_31 r_0)).elim))
      have u_lm6_34 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm6_3 hl)).elim) (fun r_1 => (u_lm6_33 r_1)))).elim))
      have u_lm6_35 : ¬v18 := (c177.elim (fun hl => ((hl u_lm6_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_34)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm6_12)).elim) (fun r_3 => (u_lm6_30 r_3)))).elim))))))
      have u_lm6_36 : ¬v112 := (c1018.elim id (fun r_0 => ((r_0 u_lm6_29)).elim))
      have u_lm6_37 : ¬v113 := (c1021.elim id (fun r_0 => ((u_lm6_31 r_0)).elim))
      exact (c1022.elim (fun hl => ((u_lm6_35 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm6_4 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm6_36 hl)).elim) (fun r_2 => (u_lm6_37 r_2)))))))
  have lm7 : ¬v3 ∨ ¬v145 := by
    by_cases hpos_0 : ¬v3
    · exact Or.inl hpos_0
    · have h_lm7_0 : v3 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm7_1
      have u_lm7_0 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 h_lm7_0)).elim))
      have u_lm7_1 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 h_lm7_0)).elim))
      have u_lm7_2 : ¬v110 := (c1008.elim id (fun r_0 => ((r_0 h_lm7_0)).elim))
      have u_lm7_3 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm7_1 hl)).elim) (fun r_1 => (u_lm7_2 r_1)))).elim))
      have u_lm7_4 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 h_lm7_0)).elim))
      have u_lm7_5 : ¬v112 := (c1018.elim id (fun r_0 => ((r_0 h_lm7_0)).elim))
      have u_lm7_6 : ¬v114 := (c1028.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_7 : ¬v115 := (c1034.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_8 : ¬v117 := (c1044.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_9 : ¬v118 := (c1051.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_10 : ¬v119 := (c1056.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_11 : ¬v121 := (c1065.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_12 : ¬v122 := (c1073.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_13 : ¬v123 := (c1079.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_14 : ¬v124 := (c1083.elim id (fun r_0 => ((r_0 u_lm7_3)).elim))
      have u_lm7_15 : v45 := (c1084.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm7_11 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm7_12 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm7_13 hl)).elim) (fun r_3 => (u_lm7_14 r_3)))))))).elim))
      have u_lm7_16 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_17 : ¬v135 := (c1166.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_18 : ¬v136 := (c1175.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_19 : ¬v140 := (c1196.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_20 : ¬v141 := (c1205.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_21 : ¬v142 := (c1212.elim id (fun r_0 => ((r_0 u_lm7_15)).elim))
      have u_lm7_22 : v58 := (c1220.elim (fun hl => ((hl h_lm7_1)).elim) (fun r_0 => r_0))
      have u_lm7_23 : v60 := (c1221.elim (fun hl => ((hl h_lm7_1)).elim) (fun r_0 => r_0))
      have u_lm7_24 : ¬v59 := (c1222.elim (fun hl => ((hl h_lm7_1)).elim) (fun r_0 => r_0))
      have u_lm7_25 : ¬v103 := (c985.elim (fun hl => ((hl u_lm7_22)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_23)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm7_24 r_2)).elim))))))
      have u_lm7_26 : v29 := (lm4.elim id (fun r_0 => ((u_lm7_24 r_0)).elim))
      have u_lm7_27 : ¬v30 := (c441.elim (fun hl => ((hl u_lm7_26)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm7_22)).elim))))
      have u_lm7_28 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_29 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_30 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_31 : ¬v128 := (c1107.elim id (fun r_0 => ((u_lm7_27 r_0)).elim))
      have u_lm7_32 : v57 := (c1109.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm7_28 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm7_29 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm7_30 hl)).elim) (fun r_3 => (u_lm7_31 r_3)))))))).elim))
      have u_lm7_33 : ¬v100 := (c981.elim (fun hl => ((hl u_lm7_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_22)).elim) (fun r_1 => r_1))))
      have u_lm7_34 : ¬v129 := (c1115.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_35 : ¬v130 := (c1125.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_36 : ¬v131 := (c1133.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_37 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm7_26)).elim))
      have u_lm7_38 : v133 := (c1145.elim (fun hl => ((u_lm7_24 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm7_34 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm7_35 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm7_36 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm7_37 hl)).elim) (fun r_4 => r_4))))))))))
      have u_lm7_39 : v31 := (c1143.elim (fun hl => ((hl u_lm7_38)).elim) (fun r_0 => r_0))
      have u_lm7_40 : ¬v2 := (lm6.elim id (fun r_0 => ((r_0 h_lm7_1)).elim))
      have u_lm7_41 : v1 := (c0.elim id (fun r_0 => ((u_lm7_40 r_0)).elim))
      have u_lm7_42 : ¬v15 := (c7.elim (fun hl => ((hl u_lm7_41)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm7_40 r_2)).elim))))))
      have u_lm7_43 : v16 := (c2.elim (fun hl => ((u_lm7_42 hl)).elim) (fun r_0 => r_0))
      have u_lm7_44 : ¬v44 := (c128.elim (fun hl => ((hl u_lm7_43)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm7_3)).elim) (fun r_1 => r_1))))
      have u_lm7_45 : ¬v14 := (c168.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm7_43)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm7_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm7_32)).elim) (fun r_3 => (u_lm7_42 r_3)))))))).elim))
      have u_lm7_46 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm7_40 r_0)).elim))
      exact (c989.elim (fun hl => ((u_lm7_45 hl)).elim) (fun r_0 => (u_lm7_46 r_0)))
  have lm8 : ¬v145 := by
    intro h_lm8_0
    have u_lm8_0 : v58 := (c1220.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => r_0))
    have u_lm8_1 : v60 := (c1221.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => r_0))
    have u_lm8_2 : ¬v59 := (c1222.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => r_0))
    have u_lm8_3 : ¬v103 := (c985.elim (fun hl => ((hl u_lm8_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm8_2 r_2)).elim))))))
    have u_lm8_4 : v29 := (lm4.elim id (fun r_0 => ((u_lm8_2 r_0)).elim))
    have u_lm8_5 : ¬v30 := (c441.elim (fun hl => ((hl u_lm8_4)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm8_0)).elim))))
    have u_lm8_6 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_7 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_8 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_9 : ¬v128 := (c1107.elim id (fun r_0 => ((u_lm8_5 r_0)).elim))
    have u_lm8_10 : v57 := (c1109.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm8_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_7 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm8_8 hl)).elim) (fun r_3 => (u_lm8_9 r_3)))))))).elim))
    have u_lm8_11 : ¬v100 := (c981.elim (fun hl => ((hl u_lm8_10)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_0)).elim) (fun r_1 => r_1))))
    have u_lm8_12 : ¬v129 := (c1115.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_13 : ¬v130 := (c1125.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_14 : ¬v131 := (c1133.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_15 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
    have u_lm8_16 : v133 := (c1145.elim (fun hl => ((u_lm8_2 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_13 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm8_14 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm8_15 hl)).elim) (fun r_4 => r_4))))))))))
    have u_lm8_17 : v31 := (c1143.elim (fun hl => ((hl u_lm8_16)).elim) (fun r_0 => r_0))
    have u_lm8_18 : ¬v2 := (lm6.elim id (fun r_0 => ((r_0 h_lm8_0)).elim))
    have u_lm8_19 : v1 := (c0.elim id (fun r_0 => ((u_lm8_18 r_0)).elim))
    have u_lm8_20 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm8_18 r_0)).elim))
    have u_lm8_21 : v14 := (c989.elim id (fun r_0 => ((u_lm8_20 r_0)).elim))
    have u_lm8_22 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm8_18 r_0)).elim))
    have u_lm8_23 : ¬v110 := (c1006.elim id (fun r_0 => ((u_lm8_18 r_0)).elim))
    have u_lm8_24 : ¬v112 := (c1016.elim id (fun r_0 => ((u_lm8_18 r_0)).elim))
    have u_lm8_25 : ¬v114 := (c1025.elim id (fun r_0 => ((r_0 u_lm8_21)).elim))
    have u_lm8_26 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm8_21)).elim))
    have u_lm8_27 : ¬v121 := (c1062.elim id (fun r_0 => ((r_0 u_lm8_21)).elim))
    have u_lm8_28 : ¬v3 := (lm7.elim id (fun r_0 => ((r_0 h_lm8_0)).elim))
    have u_lm8_29 : v4 := (c1.elim (fun hl => ((u_lm8_28 hl)).elim) (fun r_0 => r_0))
    have u_lm8_30 : ¬v16 := (c8.elim (fun hl => ((hl u_lm8_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_29)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((u_lm8_18 hl)).elim) (fun r_3 => (u_lm8_28 r_3)))).elim))))))
    have u_lm8_31 : v15 := (c2.elim id (fun r_0 => ((u_lm8_30 r_0)).elim))
    have u_lm8_32 : ¬v40 := (c112.elim (fun hl => ((hl u_lm8_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_31)).elim) (fun r_1 => r_1))))
    have u_lm8_33 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm8_28 r_0)).elim))
    have u_lm8_34 : v107 := (c1000.elim (fun hl => ((u_lm8_30 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm8_22 r_1)).elim))))
    have u_lm8_35 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm8_29)).elim))
    have u_lm8_36 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm8_35 hl)).elim) (fun r_1 => (u_lm8_23 r_1)))).elim))
    have u_lm8_37 : ¬v56 := (c163.elim (fun hl => ((hl u_lm8_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_31)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm8_36)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm8_30 r_3)).elim))))))))
    have u_lm8_38 : ¬v18 := (c177.elim (fun hl => ((hl u_lm8_31)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_36)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm8_1)).elim) (fun r_3 => (u_lm8_30 r_3)))).elim))))))
    have u_lm8_39 : ¬v111 := (c1014.elim id (fun r_0 => ((r_0 u_lm8_29)).elim))
    have u_lm8_40 : ¬v113 := (c1020.elim id (fun r_0 => ((u_lm8_28 r_0)).elim))
    exact (c1022.elim (fun hl => ((u_lm8_38 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_39 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_24 hl)).elim) (fun r_2 => (u_lm8_40 r_2)))))))
  have lm10 : v3 ∨ v2 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm10_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      by_contra h_lm10_1
      have u_lm10_0 : v1 := (c0.elim id (fun r_0 => ((h_lm10_1 r_0)).elim))
      have u_lm10_1 : v4 := (c1.elim (fun hl => ((h_lm10_0 hl)).elim) (fun r_0 => r_0))
      have u_lm10_2 : ¬v16 := (c8.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((h_lm10_1 hl)).elim) (fun r_3 => (h_lm10_0 r_3)))).elim))))))
      have u_lm10_3 : v15 := (c2.elim id (fun r_0 => ((u_lm10_2 r_0)).elim))
      have u_lm10_4 : ¬v105 := (c988.elim id (fun r_0 => ((h_lm10_1 r_0)).elim))
      have u_lm10_5 : v14 := (c989.elim id (fun r_0 => ((u_lm10_4 r_0)).elim))
      have u_lm10_6 : ¬v40 := (c112.elim (fun hl => ((hl u_lm10_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_3)).elim) (fun r_1 => r_1))))
      have u_lm10_7 : ¬v106 := (c991.elim id (fun r_0 => ((h_lm10_0 r_0)).elim))
      have u_lm10_8 : ¬v108 := (c998.elim id (fun r_0 => ((h_lm10_1 r_0)).elim))
      have u_lm10_9 : v107 := (c1000.elim (fun hl => ((u_lm10_2 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm10_8 r_1)).elim))))
      have u_lm10_10 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm10_1)).elim))
      have u_lm10_11 : ¬v110 := (c1006.elim id (fun r_0 => ((h_lm10_1 r_0)).elim))
      have u_lm10_12 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_10 hl)).elim) (fun r_1 => (u_lm10_11 r_1)))).elim))
      have u_lm10_13 : ¬v56 := (c163.elim (fun hl => ((hl u_lm10_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_12)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm10_2 r_3)).elim))))))))
      have u_lm10_14 : ¬v111 := (c1014.elim id (fun r_0 => ((r_0 u_lm10_1)).elim))
      have u_lm10_15 : ¬v112 := (c1016.elim id (fun r_0 => ((h_lm10_1 r_0)).elim))
      have u_lm10_16 : ¬v113 := (c1020.elim id (fun r_0 => ((h_lm10_0 r_0)).elim))
      have u_lm10_17 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm10_15 hl)).elim) (fun r_2 => (u_lm10_16 r_2)))))).elim))
      have u_lm10_18 : ¬v46 := (c133.elim (fun hl => ((hl u_lm10_12)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_17)).elim) (fun r_1 => r_1))))
      have u_lm10_19 : ¬v60 := (c177.elim (fun hl => ((hl u_lm10_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_12)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_17)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm10_2 r_3)).elim))))))))
      have u_lm10_20 : ¬v73 := (c310.elim (fun hl => ((hl u_lm10_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_12)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm10_17)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm10_2 r_4)).elim))))))))))
      have u_lm10_21 : ¬v114 := (c1025.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_22 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm10_3)).elim))
      have u_lm10_23 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_24 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm10_3)).elim))
      have u_lm10_25 : ¬v119 := (c1056.elim id (fun r_0 => ((r_0 u_lm10_12)).elim))
      have u_lm10_26 : ¬v120 := (c1057.elim id (fun r_0 => ((u_lm10_2 r_0)).elim))
      have u_lm10_27 : v44 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_23 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm10_24 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm10_25 hl)).elim) (fun r_3 => (u_lm10_26 r_3)))))))).elim))
      have u_lm10_28 : ¬v121 := (c1062.elim id (fun r_0 => ((r_0 u_lm10_5)).elim))
      have u_lm10_29 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm10_3)).elim))
      have u_lm10_30 : ¬v123 := (c1079.elim id (fun r_0 => ((r_0 u_lm10_12)).elim))
      have u_lm10_31 : ¬v124 := (c1081.elim id (fun r_0 => ((u_lm10_2 r_0)).elim))
      have u_lm10_32 : v45 := (c1084.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_28 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm10_29 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm10_30 hl)).elim) (fun r_3 => (u_lm10_31 r_3)))))))).elim))
      have u_lm10_33 : ¬v76 := (c732.elim (fun hl => ((hl u_lm10_27)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_32)).elim) (fun r_1 => r_1))))
      have u_lm10_34 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm10_27)).elim))
      have u_lm10_35 : ¬v135 := (c1165.elim id (fun r_0 => ((r_0 u_lm10_27)).elim))
      have u_lm10_36 : ¬v136 := (c1169.elim id (fun r_0 => ((u_lm10_18 r_0)).elim))
      have u_lm10_37 : ¬v137 := (c1176.elim id (fun r_0 => ((u_lm10_6 r_0)).elim))
      have u_lm10_38 : ¬v140 := (c1195.elim id (fun r_0 => ((r_0 u_lm10_27)).elim))
      have u_lm10_39 : ¬v141 := (c1199.elim id (fun r_0 => ((u_lm10_6 r_0)).elim))
      have u_lm10_40 : ¬v142 := (c1208.elim id (fun r_0 => ((u_lm10_18 r_0)).elim))
      have u_lm10_41 : ¬v143 := (c1216.elim id (fun r_0 => ((r_0 u_lm10_27)).elim))
      have u_lm10_42 : ¬v145 := (c1221.elim id (fun r_0 => ((u_lm10_19 r_0)).elim))
      have u_lm10_43 : v103 := (c1223.elim id (fun r_0 => ((u_lm10_42 r_0)).elim))
      have u_lm10_44 : ¬v43 := (lm3.elim (fun hl => ((u_lm10_2 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm10_3)).elim))))
      have u_lm10_45 : v42 := (c4.elim id (fun r_0 => ((u_lm10_44 r_0)).elim))
      exact (c918.elim (fun hl => ((hl u_lm10_45)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_27)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm10_32)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm10_43)).elim) (fun r_3 => (u_lm10_44 r_3)))))))))
  have lm11 : v2 := by
    by_contra h_lm11_0
    have u_lm11_0 : v1 := (c0.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_1 : ¬v105 := (c988.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_2 : v14 := (c989.elim id (fun r_0 => ((u_lm11_1 r_0)).elim))
    have u_lm11_3 : ¬v108 := (c998.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_4 : ¬v110 := (c1006.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_5 : ¬v112 := (c1016.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_6 : ¬v114 := (c1025.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
    have u_lm11_7 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
    have u_lm11_8 : ¬v121 := (c1062.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
    have u_lm11_9 : ¬v145 := lm8
    have u_lm11_10 : v103 := (c1223.elim id (fun r_0 => ((u_lm11_9 r_0)).elim))
    have u_lm11_11 : v3 := (lm10.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
    have u_lm11_12 : ¬v15 := (c7.elim (fun hl => ((hl u_lm11_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_11)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm11_0 r_2)).elim))))))
    have u_lm11_13 : v16 := (c2.elim (fun hl => ((u_lm11_12 hl)).elim) (fun r_0 => r_0))
    have u_lm11_14 : ¬v41 := (c113.elim (fun hl => ((hl u_lm11_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_13)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm11_12 r_2)).elim))))))
    have u_lm11_15 : v106 := (c993.elim (fun hl => ((u_lm11_12 hl)).elim) (fun r_0 => r_0))
    have u_lm11_16 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm11_11)).elim))
    have u_lm11_17 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm11_11)).elim))
    have u_lm11_18 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_17 hl)).elim) (fun r_1 => (u_lm11_4 r_1)))).elim))
    have u_lm11_19 : ¬v44 := (c128.elim (fun hl => ((hl u_lm11_13)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_18)).elim) (fun r_1 => r_1))))
    have u_lm11_20 : ¬v57 := (c168.elim (fun hl => ((hl u_lm11_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_13)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_18)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm11_12 r_3)).elim))))))))
    have u_lm11_21 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm11_11)).elim))
    have u_lm11_22 : ¬v115 := (c1033.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
    have u_lm11_23 : ¬v116 := (c1035.elim id (fun r_0 => ((u_lm11_12 r_0)).elim))
    have u_lm11_24 : v43 := (c1038.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_22 hl)).elim) (fun r_2 => (u_lm11_23 r_2)))))).elim))
    have u_lm11_25 : ¬v118 := (c1050.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
    have u_lm11_26 : ¬v119 := (c1053.elim id (fun r_0 => ((u_lm11_12 r_0)).elim))
    have u_lm11_27 : v120 := (c1059.elim (fun hl => ((u_lm11_19 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_25 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm11_26 hl)).elim) (fun r_3 => r_3))))))))
    have u_lm11_28 : ¬v122 := (c1072.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
    have u_lm11_29 : ¬v123 := (c1076.elim id (fun r_0 => ((u_lm11_12 r_0)).elim))
    have u_lm11_30 : ¬v124 := (c1083.elim id (fun r_0 => ((r_0 u_lm11_18)).elim))
    have u_lm11_31 : v45 := (c1084.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_8 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_28 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm11_29 hl)).elim) (fun r_3 => (u_lm11_30 r_3)))))))).elim))
    have u_lm11_32 : ¬v75 := (c728.elim (fun hl => ((hl u_lm11_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_31)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm11_19 r_2)).elim))))))
    have u_lm11_33 : ¬v134 := (c1153.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_34 : ¬v135 := (c1164.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_35 : ¬v136 := (c1173.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_36 : ¬v137 := (c1180.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_37 : ¬v138 := (c1182.elim id (fun r_0 => ((u_lm11_14 r_0)).elim))
    have u_lm11_38 : ¬v140 := (c1194.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_39 : ¬v141 := (c1203.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_40 : ¬v142 := (c1207.elim id (fun r_0 => ((u_lm11_14 r_0)).elim))
    have u_lm11_41 : ¬v143 := (c1215.elim id (fun r_0 => ((r_0 u_lm11_24)).elim))
    have u_lm11_42 : ¬v144 := (c1218.elim id (fun r_0 => ((u_lm11_19 r_0)).elim))
    have u_lm11_43 : v74 := (c1219.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_38 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_39 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm11_40 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm11_41 hl)).elim) (fun r_4 => (u_lm11_42 r_4)))))))))).elim))
    have u_lm11_44 : ¬v18 := (c334.elim (fun hl => ((hl u_lm11_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_13)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_18)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm11_43)).elim) (fun r_4 => (u_lm11_12 r_4)))).elim))))))))
    have u_lm11_45 : v113 := (c1022.elim (fun hl => ((u_lm11_44 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_21 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_5 hl)).elim) (fun r_2 => r_2))))))
    have u_lm11_46 : v4 := (c1021.elim (fun hl => ((hl u_lm11_45)).elim) (fun r_0 => r_0))
    have u_lm11_47 : ¬v30 := (c51.elim (fun hl => ((hl u_lm11_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_46)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((h_lm11_0 r_3)).elim))))))))
    have u_lm11_48 : v29 := (c3.elim id (fun r_0 => ((u_lm11_47 r_0)).elim))
    have u_lm11_49 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 u_lm11_48)).elim))
    have u_lm11_50 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 u_lm11_48)).elim))
    have u_lm11_51 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 u_lm11_48)).elim))
    have u_lm11_52 : ¬v128 := (c1107.elim id (fun r_0 => ((u_lm11_47 r_0)).elim))
    exact (c1109.elim (fun hl => ((u_lm11_20 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_49 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_50 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm11_51 hl)).elim) (fun r_3 => (u_lm11_52 r_3)))))))))
  have lm12 : ¬v106 := by
    intro h_lm12_0
    have u_lm12_0 : v1 := (c990.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_0 => r_0))
    have u_lm12_1 : v3 := (c991.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_0 => r_0))
    have u_lm12_2 : ¬v2 := (c992.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_0 => r_0))
    exact (u_lm12_2 lm11)
  have lm16 : v15 := by
    by_contra h_lm16_0
    have u_lm16_0 : v16 := (c2.elim (fun hl => ((h_lm16_0 hl)).elim) (fun r_0 => r_0))
    have u_lm16_1 : v106 := (c993.elim (fun hl => ((h_lm16_0 hl)).elim) (fun r_0 => r_0))
    exact (lm12 u_lm16_1)
  have lm23 : ¬v3 := by
    intro h_lm23_0
    have u_lm23_0 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 h_lm23_0)).elim))
    have u_lm23_1 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 h_lm23_0)).elim))
    have u_lm23_2 : ¬v110 := (c1008.elim id (fun r_0 => ((r_0 h_lm23_0)).elim))
    have u_lm23_3 : v17 := (c1009.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm23_1 hl)).elim) (fun r_1 => (u_lm23_2 r_1)))).elim))
    have u_lm23_4 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 h_lm23_0)).elim))
    have u_lm23_5 : ¬v112 := (c1018.elim id (fun r_0 => ((r_0 h_lm23_0)).elim))
    have u_lm23_6 : ¬v114 := (c1028.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_7 : ¬v115 := (c1034.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_8 : ¬v117 := (c1044.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_9 : ¬v118 := (c1051.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_10 : ¬v119 := (c1056.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_11 : ¬v121 := (c1065.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_12 : ¬v122 := (c1073.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_13 : ¬v123 := (c1079.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_14 : ¬v124 := (c1083.elim id (fun r_0 => ((r_0 u_lm23_3)).elim))
    have u_lm23_15 : v45 := (c1084.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm23_11 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_12 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm23_13 hl)).elim) (fun r_3 => (u_lm23_14 r_3)))))))).elim))
    have u_lm23_16 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_17 : ¬v135 := (c1166.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_18 : ¬v136 := (c1175.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_19 : ¬v140 := (c1196.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_20 : ¬v141 := (c1205.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_21 : ¬v142 := (c1212.elim id (fun r_0 => ((r_0 u_lm23_15)).elim))
    have u_lm23_22 : ¬v145 := (lm7.elim (fun hl => ((hl h_lm23_0)).elim) (fun r_0 => r_0))
    have u_lm23_23 : v103 := (c1223.elim id (fun r_0 => ((u_lm23_22 r_0)).elim))
    have u_lm23_24 : v2 := lm11
    have u_lm23_25 : ¬v16 := (c17.elim (fun hl => ((hl u_lm23_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm23_0)).elim) (fun r_1 => r_1))))
    have u_lm23_26 : v15 := (c2.elim id (fun r_0 => ((u_lm23_25 r_0)).elim))
    have u_lm23_27 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm23_24)).elim))
    have u_lm23_28 : v108 := (c1000.elim (fun hl => ((u_lm23_25 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_0 hl)).elim) (fun r_1 => r_1))))
    have u_lm23_29 : ¬v120 := (c1057.elim id (fun r_0 => ((u_lm23_25 r_0)).elim))
    have u_lm23_30 : v44 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm23_8 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_9 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm23_10 hl)).elim) (fun r_3 => (u_lm23_29 r_3)))))))).elim))
    have u_lm23_31 : ¬v76 := (c732.elim (fun hl => ((hl u_lm23_30)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_15)).elim) (fun r_1 => r_1))))
    have u_lm23_32 : ¬v137 := (c1181.elim id (fun r_0 => ((r_0 u_lm23_30)).elim))
    have u_lm23_33 : ¬v143 := (c1216.elim id (fun r_0 => ((r_0 u_lm23_30)).elim))
    have u_lm23_34 : ¬v43 := (lm3.elim (fun hl => ((u_lm23_25 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm23_26)).elim))))
    have u_lm23_35 : v42 := (c4.elim id (fun r_0 => ((u_lm23_34 r_0)).elim))
    exact (c918.elim (fun hl => ((hl u_lm23_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_30)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm23_15)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm23_23)).elim) (fun r_3 => (u_lm23_34 r_3)))))))))
  have lm27 : ¬v29 := by
    intro h_lm27_0
    have u_lm27_0 : ¬v125 := (c1090.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_1 : ¬v126 := (c1098.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_2 : ¬v127 := (c1104.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_3 : ¬v128 := (c1108.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_4 : v57 := (c1109.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm27_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm27_1 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm27_2 hl)).elim) (fun r_3 => (u_lm27_3 r_3)))))))).elim))
    have u_lm27_5 : ¬v129 := (c1115.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_6 : ¬v130 := (c1125.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_7 : ¬v131 := (c1133.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_8 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 h_lm27_0)).elim))
    have u_lm27_9 : ¬v145 := lm8
    have u_lm27_10 : v103 := (c1223.elim id (fun r_0 => ((u_lm27_9 r_0)).elim))
    have u_lm27_11 : v2 := lm11
    have u_lm27_12 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm27_11)).elim))
    have u_lm27_13 : v15 := (c993.elim id (fun r_0 => ((u_lm27_12 r_0)).elim))
    have u_lm27_14 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm27_11)).elim))
    have u_lm27_15 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm27_11)).elim))
    have u_lm27_16 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm27_11)).elim))
    have u_lm27_17 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_18 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_19 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_20 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_21 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_22 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm27_13)).elim))
    have u_lm27_23 : v3 := (lm5.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm27_11)).elim) (fun r_1 => (r_1 h_lm27_0)))).elim))
    exact (lm23 u_lm27_23)
  have lm28 : ¬v17 := by
    intro h_lm28_0
    have u_lm28_0 : ¬v114 := (c1028.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_1 : ¬v115 := (c1034.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_2 : ¬v117 := (c1044.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_3 : ¬v118 := (c1051.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_4 : ¬v119 := (c1056.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_5 : ¬v121 := (c1065.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_6 : ¬v122 := (c1073.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_7 : ¬v123 := (c1079.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_8 : ¬v124 := (c1083.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
    have u_lm28_9 : v45 := (c1084.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm28_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm28_6 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm28_7 hl)).elim) (fun r_3 => (u_lm28_8 r_3)))))))).elim))
    have u_lm28_10 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_11 : ¬v135 := (c1166.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_12 : ¬v136 := (c1175.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_13 : ¬v140 := (c1196.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_14 : ¬v141 := (c1205.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_15 : ¬v142 := (c1212.elim id (fun r_0 => ((r_0 u_lm28_9)).elim))
    have u_lm28_16 : ¬v145 := lm8
    have u_lm28_17 : v103 := (c1223.elim id (fun r_0 => ((u_lm28_16 r_0)).elim))
    have u_lm28_18 : v2 := lm11
    have u_lm28_19 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm28_18)).elim))
    have u_lm28_20 : v15 := (c993.elim id (fun r_0 => ((u_lm28_19 r_0)).elim))
    have u_lm28_21 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm28_18)).elim))
    have u_lm28_22 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm28_18)).elim))
    have u_lm28_23 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm28_18)).elim))
    have u_lm28_24 : ¬v3 := lm23
    have u_lm28_25 : v4 := (c1.elim (fun hl => ((u_lm28_24 hl)).elim) (fun r_0 => r_0))
    exact (c18.elim (fun hl => ((hl u_lm28_18)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_25)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_2 => (u_lm28_24 r_2)))))))
  have lm30 : v16 := by
    by_contra h_lm30_0
    have u_lm30_0 : v15 := (c2.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
    have u_lm30_1 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_2 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_3 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_4 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_5 : ¬v120 := (c1057.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
    have u_lm30_6 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_7 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm30_0)).elim))
    have u_lm30_8 : ¬v124 := (c1081.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
    have u_lm30_9 : ¬v43 := (lm3.elim (fun hl => ((h_lm30_0 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm30_0)).elim))))
    have u_lm30_10 : v42 := (c4.elim id (fun r_0 => ((u_lm30_9 r_0)).elim))
    have u_lm30_11 : v116 := (c1038.elim (fun hl => ((u_lm30_9 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm30_1 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_2 hl)).elim) (fun r_2 => r_2))))))
    have u_lm30_12 : v17 := (c1036.elim (fun hl => ((hl u_lm30_11)).elim) (fun r_0 => r_0))
    exact (lm28 u_lm30_12)
  have lm31 : v18 := by
    by_contra h_lm31_0
    have u_lm31_0 : ¬v115 := (c1031.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
    have u_lm31_1 : ¬v119 := (c1054.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
    have u_lm31_2 : ¬v124 := (c1082.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
    have u_lm31_3 : ¬v145 := lm8
    have u_lm31_4 : v103 := (c1223.elim id (fun r_0 => ((u_lm31_3 r_0)).elim))
    have u_lm31_5 : v2 := lm11
    have u_lm31_6 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm31_5)).elim))
    have u_lm31_7 : v15 := (c993.elim id (fun r_0 => ((u_lm31_6 r_0)).elim))
    have u_lm31_8 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm31_5)).elim))
    have u_lm31_9 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm31_5)).elim))
    have u_lm31_10 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm31_5)).elim))
    have u_lm31_11 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm31_7)).elim))
    have u_lm31_12 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 u_lm31_7)).elim))
    have u_lm31_13 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm31_7)).elim))
    have u_lm31_14 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 u_lm31_7)).elim))
    have u_lm31_15 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm31_7)).elim))
    have u_lm31_16 : ¬v3 := lm23
    have u_lm31_17 : v4 := (c1.elim (fun hl => ((u_lm31_16 hl)).elim) (fun r_0 => r_0))
    have u_lm31_18 : ¬v17 := (c18.elim (fun hl => ((hl u_lm31_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm31_17)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm31_16 r_2)).elim))))))
    have u_lm31_19 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm31_16 r_0)).elim))
    have u_lm31_20 : v16 := (c1000.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm31_8 hl)).elim) (fun r_1 => (u_lm31_19 r_1)))).elim))
    have u_lm31_21 : ¬v42 := (c121.elim (fun hl => ((hl u_lm31_7)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm31_20)).elim) (fun r_1 => r_1))))
    have u_lm31_22 : v43 := (c4.elim (fun hl => ((u_lm31_21 hl)).elim) (fun r_0 => r_0))
    have u_lm31_23 : v110 := (c1009.elim (fun hl => ((u_lm31_18 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm31_9 hl)).elim) (fun r_1 => r_1))))
    have u_lm31_24 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm31_17)).elim))
    have u_lm31_25 : ¬v113 := (c1020.elim id (fun r_0 => ((u_lm31_16 r_0)).elim))
    exact (c1022.elim (fun hl => ((h_lm31_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm31_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm31_24 hl)).elim) (fun r_2 => (u_lm31_25 r_2)))))))
  have lm34 : v59 := by
    by_contra h_lm34_0
    have u_lm34_0 : v58 := (c5.elim id (fun r_0 => ((h_lm34_0 r_0)).elim))
    have u_lm34_1 : v29 := (lm4.elim id (fun r_0 => ((h_lm34_0 r_0)).elim))
    exact (lm27 u_lm34_1)
  have lm42 : False := by
    have u_lm42_0 : ¬v145 := lm8
    have u_lm42_1 : v103 := (c1223.elim id (fun r_0 => ((u_lm42_0 r_0)).elim))
    have u_lm42_2 : v2 := lm11
    have u_lm42_3 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm42_2)).elim))
    have u_lm42_4 : v15 := (c993.elim id (fun r_0 => ((u_lm42_3 r_0)).elim))
    have u_lm42_5 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm42_2)).elim))
    have u_lm42_6 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm42_2)).elim))
    have u_lm42_7 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm42_2)).elim))
    have u_lm42_8 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_9 : ¬v115 := (c1032.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_10 : ¬v117 := (c1042.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_11 : ¬v118 := (c1049.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_12 : ¬v121 := (c1063.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_13 : ¬v122 := (c1071.elim id (fun r_0 => ((r_0 u_lm42_4)).elim))
    have u_lm42_14 : ¬v3 := lm23
    have u_lm42_15 : v4 := (c1.elim (fun hl => ((u_lm42_14 hl)).elim) (fun r_0 => r_0))
    have u_lm42_16 : ¬v17 := (c18.elim (fun hl => ((hl u_lm42_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm42_15)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm42_14 r_2)).elim))))))
    have u_lm42_17 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm42_14 r_0)).elim))
    have u_lm42_18 : v16 := (c1000.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm42_5 hl)).elim) (fun r_1 => (u_lm42_17 r_1)))).elim))
    have u_lm42_19 : ¬v42 := (c121.elim (fun hl => ((hl u_lm42_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm42_18)).elim) (fun r_1 => r_1))))
    have u_lm42_20 : v43 := (c4.elim (fun hl => ((u_lm42_19 hl)).elim) (fun r_0 => r_0))
    have u_lm42_21 : v110 := (c1009.elim (fun hl => ((u_lm42_16 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm42_6 hl)).elim) (fun r_1 => r_1))))
    have u_lm42_22 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm42_15)).elim))
    have u_lm42_23 : ¬v113 := (c1020.elim id (fun r_0 => ((u_lm42_14 r_0)).elim))
    have u_lm42_24 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm42_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm42_22 hl)).elim) (fun r_2 => (u_lm42_23 r_2)))))).elim))
    have u_lm42_25 : ¬v45 := (c129.elim (fun hl => ((hl u_lm42_18)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm42_24)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm42_16 r_2)).elim))))))
    have u_lm42_26 : ¬v59 := (c175.elim (fun hl => ((hl u_lm42_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm42_18)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm42_24)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm42_16 r_3)).elim))))))))
    exact (u_lm42_26 lm34)
  exact lm42

private lemma c3_34_c7 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c8 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact hl_3 hxA
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c17 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c18 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c43 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ (1 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg3 : x = 1 * q + 2
      · subst hg3; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c51 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg2 : x = 1 * q + 1
      · subst hg2; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c67 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c112 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(4 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c113 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 4 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 2 * q + 2
      · subst hg15; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c121 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c122 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c128 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c129 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c133 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c162 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(6 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c163 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c168 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 2 * q + 2
      · subst hg15; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c175 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 10 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c177 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 11 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c303 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma c3_34_c310 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 12 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma c3_34_c334 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 13 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 2 * q + 2
      · subst hg15; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma c3_34_c441 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(3 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c727 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(8 * q + 13 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c728 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ ¬(8 * q + 14 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg44 : x = 4 * q + 7
      · subst hg44; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c732 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ ¬(8 * q + 15 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c918 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 20 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg43 : x = 4 * q + 6
      · subst hg43; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_34_c981 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 8 ∈ Set.range a) ∨ ¬(6 * q + 9 ∈ Set.range a) ∨ ¬(12 * q + 17 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_c985 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 9 ∈ Set.range a) ∨ ¬(6 * q + 11 ∈ Set.range a) ∨ ¬(12 * q + 20 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg59 : x = 6 * q + 10
      · subst hg59; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_34_f989 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 2 * q + 1 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) (hrb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) :
    (2 * q + 1 ∈ Set.range a) ∨ ((1 * q + 0 ∈ Set.range a) ∧ (1 * q + 1 ∈ Set.range a)) := by
  by_cases htgt : (2 * q + 1 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 2 * q + 1) (lo := 1 * q + 0) (hi := 1 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, hrb⟩)
    have hu_eq : u = 1 * q + 0 := by omega
    have hv_eq : v = 1 * q + 1 := by omega
    exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f993 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 2 * q + 2 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) (hrb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) :
    (2 * q + 2 ∈ Set.range a) ∨ ((1 * q + 0 ∈ Set.range a) ∧ (1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a)) := by
  by_cases htgt : (2 * q + 2 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 2 * q + 2) (lo := 1 * q + 0) (hi := 1 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, hrb⟩)
    have hu_eq : u = 1 * q + 0 := by omega
    have hv_eq : v = 1 * q + 2 := by omega
    exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega)⟩

private lemma c3_34_f1000 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 2 * q + 3 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) (hrb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) :
    (2 * q + 3 ∈ Set.range a) ∨ ((1 * q + 0 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a)) ∨ ((1 * q + 1 ∈ Set.range a) ∧ (1 * q + 2 ∈ Set.range a)) := by
  by_cases htgt : (2 * q + 3 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 2 * q + 3) (lo := 1 * q + 0) (hi := 1 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, hrb⟩)
    by_cases hpair107 : u = 1 * q + 0
    · left
      have hv_eq : v = 1 * q + 3 := by omega
      exact ⟨hpair107 ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega), hgap (1 * q + 2) (by omega) (by omega)⟩
    · right
      have hu_eq : u = 1 * q + 1 := by omega
      have hv_eq : v = 1 * q + 2 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f1009 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 2 * q + 4 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) (hrb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) :
    (2 * q + 4 ∈ Set.range a) ∨ ((1 * q + 0 ∈ Set.range a) ∧ (1 * q + 4 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a)) ∨ ((1 * q + 1 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a)) := by
  by_cases htgt : (2 * q + 4 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 2 * q + 4) (lo := 1 * q + 0) (hi := 1 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, hrb⟩)
    by_cases hpair109 : u = 1 * q + 0
    · left
      have hv_eq : v = 1 * q + 4 := by omega
      exact ⟨hpair109 ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega), hgap (1 * q + 2) (by omega) (by omega), hgap (1 * q + 3) (by omega) (by omega)⟩
    · right
      have hu_eq : u = 1 * q + 1 := by omega
      have hv_eq : v = 1 * q + 3 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 2) (by omega) (by omega)⟩

private lemma c3_34_f1022 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 2 * q + 5 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) (hrb : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a)) :
    (2 * q + 5 ∈ Set.range a) ∨ ((1 * q + 0 ∈ Set.range a) ∧ (1 * q + 5 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 4 ∈ Set.range a)) ∨ ((1 * q + 1 ∈ Set.range a) ∧ (1 * q + 4 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a)) ∨ ((1 * q + 2 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a)) := by
  by_cases htgt : (2 * q + 5 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 2 * q + 5) (lo := 1 * q + 0) (hi := 1 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨1 * q + 0, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨1 * q + 0, by omega, by omega, hrb⟩)
    by_cases hpair111 : u = 1 * q + 0
    · left
      have hv_eq : v = 1 * q + 5 := by omega
      exact ⟨hpair111 ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 1) (by omega) (by omega), hgap (1 * q + 2) (by omega) (by omega), hgap (1 * q + 3) (by omega) (by omega), hgap (1 * q + 4) (by omega) (by omega)⟩
    · right
      by_cases hpair112 : u = 1 * q + 1
      · left
        have hv_eq : v = 1 * q + 4 := by omega
        exact ⟨hpair112 ▸ huA, hv_eq ▸ hvA, hgap (1 * q + 2) (by omega) (by omega), hgap (1 * q + 3) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 1 * q + 2 := by omega
        have hv_eq : v = 1 * q + 3 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f1038 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 6 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) (hrb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) :
    (4 * q + 6 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 6 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 6) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 2, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 2, by omega, by omega, hrb⟩)
    by_cases hpair114 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 6 := by omega
      exact ⟨hpair114 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
    · right
      by_cases hpair115 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 5 := by omega
        exact ⟨hpair115 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 2 * q + 2 := by omega
        have hv_eq : v = 2 * q + 4 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega)⟩

private lemma c3_34_f1059 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 7 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) (hrb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) :
    (4 * q + 7 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) ∨ ((2 * q + 3 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 7 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 7) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 2, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 2, by omega, by omega, hrb⟩)
    by_cases hpair117 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 7 := by omega
      exact ⟨hpair117 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega)⟩
    · right
      by_cases hpair118 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 6 := by omega
        exact ⟨hpair118 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
      · right
        by_cases hpair119 : u = 2 * q + 2
        · left
          have hv_eq : v = 2 * q + 5 := by omega
          exact ⟨hpair119 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 2 * q + 3 := by omega
          have hv_eq : v = 2 * q + 4 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f1084 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 8 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) (hrb : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a)) :
    (4 * q + 8 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 8 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 7 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 3 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 8 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 8) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 2, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 2, by omega, by omega, hrb⟩)
    by_cases hpair121 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 8 := by omega
      exact ⟨hpair121 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega), hgap (2 * q + 7) (by omega) (by omega)⟩
    · right
      by_cases hpair122 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 7 := by omega
        exact ⟨hpair122 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega)⟩
      · right
        by_cases hpair123 : u = 2 * q + 2
        · left
          have hv_eq : v = 2 * q + 6 := by omega
          exact ⟨hpair123 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 2 * q + 3 := by omega
          have hv_eq : v = 2 * q + 5 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 4) (by omega) (by omega)⟩

private lemma c3_34_f1109 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 6 * q + 8 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a)) (hrb : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a)) :
    (6 * q + 8 ∈ Set.range a) ∨ ((3 * q + 0 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)) ∨ ((3 * q + 1 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)) ∨ ((3 * q + 2 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)) ∨ ((3 * q + 3 ∈ Set.range a) ∧ (3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a)) := by
  by_cases htgt : (6 * q + 8 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 6 * q + 8) (lo := 3 * q + 0) (hi := 3 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨3 * q + 4, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨3 * q + 4, by omega, by omega, hrb⟩)
    by_cases hpair125 : u = 3 * q + 0
    · left
      have hv_eq : v = 3 * q + 8 := by omega
      exact ⟨hpair125 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 1) (by omega) (by omega), hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega)⟩
    · right
      by_cases hpair126 : u = 3 * q + 1
      · left
        have hv_eq : v = 3 * q + 7 := by omega
        exact ⟨hpair126 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega)⟩
      · right
        by_cases hpair127 : u = 3 * q + 2
        · left
          have hv_eq : v = 3 * q + 6 := by omega
          exact ⟨hpair127 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 3 * q + 3 := by omega
          have hv_eq : v = 3 * q + 5 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 4) (by omega) (by omega)⟩

private lemma c3_34_f1145 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 6 * q + 10 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a)) (hrb : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a)) :
    (6 * q + 10 ∈ Set.range a) ∨ ((3 * q + 0 ∈ Set.range a) ∧ (3 * q + 10 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 9 ∈ Set.range a)) ∨ ((3 * q + 1 ∈ Set.range a) ∧ (3 * q + 9 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a)) ∨ ((3 * q + 2 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)) ∨ ((3 * q + 3 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)) ∨ ((3 * q + 4 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)) := by
  by_cases htgt : (6 * q + 10 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 6 * q + 10) (lo := 3 * q + 0) (hi := 3 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨3 * q + 4, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨3 * q + 4, by omega, by omega, hrb⟩)
    by_cases hpair129 : u = 3 * q + 0
    · left
      have hv_eq : v = 3 * q + 10 := by omega
      exact ⟨hpair129 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 1) (by omega) (by omega), hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega), hgap (3 * q + 9) (by omega) (by omega)⟩
    · right
      by_cases hpair130 : u = 3 * q + 1
      · left
        have hv_eq : v = 3 * q + 9 := by omega
        exact ⟨hpair130 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega)⟩
      · right
        by_cases hpair131 : u = 3 * q + 2
        · left
          have hv_eq : v = 3 * q + 8 := by omega
          exact ⟨hpair131 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega)⟩
        · right
          by_cases hpair132 : u = 3 * q + 3
          · left
            have hv_eq : v = 3 * q + 7 := by omega
            exact ⟨hpair132 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega)⟩
          · right
            have hu_eq : u = 3 * q + 4 := by omega
            have hv_eq : v = 3 * q + 6 := by omega
            exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 5) (by omega) (by omega)⟩

private lemma c3_34_f1188 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 8 * q + 11 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a)) (hrb : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a)) :
    (8 * q + 11 ∈ Set.range a) ∨ ((4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)) ∨ ((4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)) ∨ ((4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)) ∨ ((4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)) ∨ ((4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)) ∨ ((4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)) := by
  by_cases htgt : (8 * q + 11 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 8 * q + 11) (lo := 4 * q + 0) (hi := 4 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨4 * q + 5, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨4 * q + 5, by omega, by omega, hrb⟩)
    by_cases hpair134 : u = 4 * q + 0
    · left
      have hv_eq : v = 4 * q + 11 := by omega
      exact ⟨hpair134 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 1) (by omega) (by omega), hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega), hgap (4 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair135 : u = 4 * q + 1
      · left
        have hv_eq : v = 4 * q + 10 := by omega
        exact ⟨hpair135 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair136 : u = 4 * q + 2
        · left
          have hv_eq : v = 4 * q + 9 := by omega
          exact ⟨hpair136 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega)⟩
        · right
          by_cases hpair137 : u = 4 * q + 3
          · left
            have hv_eq : v = 4 * q + 8 := by omega
            exact ⟨hpair137 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega)⟩
          · right
            by_cases hpair138 : u = 4 * q + 4
            · left
              have hv_eq : v = 4 * q + 7 := by omega
              exact ⟨hpair138 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega)⟩
            · right
              have hu_eq : u = 4 * q + 5 := by omega
              have hv_eq : v = 4 * q + 6 := by omega
              exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f1219 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 8 * q + 13 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a)) (hrb : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a)) :
    (8 * q + 13 ∈ Set.range a) ∨ ((4 * q + 2 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)) ∨ ((4 * q + 3 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)) ∨ ((4 * q + 4 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)) ∨ ((4 * q + 5 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)) ∨ ((4 * q + 6 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a)) := by
  by_cases htgt : (8 * q + 13 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 8 * q + 13) (lo := 4 * q + 0) (hi := 4 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨4 * q + 5, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨4 * q + 5, by omega, by omega, hrb⟩)
    by_cases hpair140 : u = 4 * q + 2
    · left
      have hv_eq : v = 4 * q + 11 := by omega
      exact ⟨hpair140 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega), hgap (4 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair141 : u = 4 * q + 3
      · left
        have hv_eq : v = 4 * q + 10 := by omega
        exact ⟨hpair141 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair142 : u = 4 * q + 4
        · left
          have hv_eq : v = 4 * q + 9 := by omega
          exact ⟨hpair142 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega)⟩
        · right
          by_cases hpair143 : u = 4 * q + 5
          · left
            have hv_eq : v = 4 * q + 8 := by omega
            exact ⟨hpair143 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega)⟩
          · right
            have hu_eq : u = 4 * q + 6 := by omega
            have hv_eq : v = 4 * q + 7 := by omega
            exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_34_f1223 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 12 * q + 20 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (6 * q + 9 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a)) (hrb : (6 * q + 9 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a)) :
    (12 * q + 20 ∈ Set.range a) ∨ ((6 * q + 9 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)) := by
  by_cases htgt : (12 * q + 20 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 12 * q + 20) (lo := 6 * q + 0) (hi := 6 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨6 * q + 9, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨6 * q + 9, by omega, by omega, hrb⟩)
    have hu_eq : u = 6 * q + 9 := by omega
    have hv_eq : v = 6 * q + 11 := by omega
    exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 10) (by omega) (by omega)⟩

/-- **Core Hit Theorem (`c3_34`):** For every strictly increasing positive
    SOCF sequence `a` and every `q ≥ 1`, some `(m, i) ∈ cPairs_c3_34` has `m*q + i ∈ D2 a`. -/
theorem l6_hit_d2_c3_34 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ p ∈ cPairs_c3_34, p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a := by
  by_contra hno
  push_neg at hno
  have hnd : ∀ m i : ℕ, (m, i) ∈ cPairs_c3_34 → m * q + i ∉ Erdos839LogUB64_99.D2 a :=
    fun m i hm => hno (m, i) hm
  have c0 : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 0) (by omega)
      (hnd 1 0 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 1 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c1 : (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 2) (by omega)
      (hnd 1 2 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 3 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c2 : (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 2 * q + 2) (by omega)
      (hnd 2 2 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 2 3 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c3 : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 3 * q + 4) (by omega)
      (hnd 3 4 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 3 5 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c4 : (4 * q + 5 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 4 * q + 5) (by omega)
      (hnd 4 5 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 4 6 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c5 : (6 * q + 9 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 6 * q + 9) (by omega)
      (hnd 6 9 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 6 10 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  let w105 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 1 ∈ Set.range a)
  let w106 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a)
  let w107 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a)
  let w108 : Prop := (1 * q + 1 ∈ Set.range a) ∧ (1 * q + 2 ∈ Set.range a)
  let w109 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 4 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a)
  let w110 : Prop := (1 * q + 1 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a)
  let w111 : Prop := (1 * q + 0 ∈ Set.range a) ∧ (1 * q + 5 ∈ Set.range a) ∧ ¬(1 * q + 1 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a) ∧ ¬(1 * q + 4 ∈ Set.range a)
  let w112 : Prop := (1 * q + 1 ∈ Set.range a) ∧ (1 * q + 4 ∈ Set.range a) ∧ ¬(1 * q + 2 ∈ Set.range a) ∧ ¬(1 * q + 3 ∈ Set.range a)
  let w113 : Prop := (1 * q + 2 ∈ Set.range a) ∧ (1 * q + 3 ∈ Set.range a)
  let w114 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w115 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w116 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w117 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)
  let w118 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w119 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w120 : Prop := (2 * q + 3 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a)
  let w121 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 8 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 7 ∈ Set.range a)
  let w122 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)
  let w123 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w124 : Prop := (2 * q + 3 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w125 : Prop := (3 * q + 0 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)
  let w126 : Prop := (3 * q + 1 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)
  let w127 : Prop := (3 * q + 2 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)
  let w128 : Prop := (3 * q + 3 ∈ Set.range a) ∧ (3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a)
  let w129 : Prop := (3 * q + 0 ∈ Set.range a) ∧ (3 * q + 10 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 9 ∈ Set.range a)
  let w130 : Prop := (3 * q + 1 ∈ Set.range a) ∧ (3 * q + 9 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a)
  let w131 : Prop := (3 * q + 2 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)
  let w132 : Prop := (3 * q + 3 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)
  let w133 : Prop := (3 * q + 4 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)
  let w134 : Prop := (4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)
  let w135 : Prop := (4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)
  let w136 : Prop := (4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)
  let w137 : Prop := (4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)
  let w138 : Prop := (4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)
  let w139 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)
  let w140 : Prop := (4 * q + 2 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)
  let w141 : Prop := (4 * q + 3 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)
  let w142 : Prop := (4 * q + 4 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)
  let w143 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)
  let w144 : Prop := (4 * q + 6 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a)
  let w145 : Prop := (6 * q + 9 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)
  have c7 := c3_34_c7 a hpos hmono hsocf q
  have c8 := c3_34_c8 a hpos hmono hsocf q
  have c17 := c3_34_c17 a hpos hmono hsocf q
  have c18 := c3_34_c18 a hpos hmono hsocf q
  have c43 := c3_34_c43 a hpos hmono hsocf q
  have c51 := c3_34_c51 a hpos hmono hsocf q
  have c67 := c3_34_c67 a hpos hmono hsocf q
  have c112 := c3_34_c112 a hpos hmono hsocf q
  have c113 := c3_34_c113 a hpos hmono hsocf q
  have c121 := c3_34_c121 a hpos hmono hsocf q
  have c122 := c3_34_c122 a hpos hmono hsocf q
  have c128 := c3_34_c128 a hpos hmono hsocf q
  have c129 := c3_34_c129 a hpos hmono hsocf q
  have c133 := c3_34_c133 a hpos hmono hsocf q
  have c162 := c3_34_c162 a hpos hmono hsocf q
  have c163 := c3_34_c163 a hpos hmono hsocf q
  have c168 := c3_34_c168 a hpos hmono hsocf q
  have c175 := c3_34_c175 a hpos hmono hsocf q
  have c177 := c3_34_c177 a hpos hmono hsocf q
  have c303 := c3_34_c303 a hpos hmono hsocf q
  have c310 := c3_34_c310 a hpos hmono hsocf q
  have c334 := c3_34_c334 a hpos hmono hsocf q
  have c441 := c3_34_c441 a hpos hmono hsocf q
  have c727 := c3_34_c727 a hpos hmono hsocf q
  have c728 := c3_34_c728 a hpos hmono hsocf q
  have c732 := c3_34_c732 a hpos hmono hsocf q
  have c918 := c3_34_c918 a hpos hmono hsocf q
  have c981 := c3_34_c981 a hpos hmono hsocf q
  have c985 := c3_34_c985 a hpos hmono hsocf q
  have c987 : ¬w105 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c988 : ¬w105 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c989 : (2 * q + 1 ∈ Set.range a) ∨ w105 := c3_34_f989 a hmono q hq (hnd 2 1 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c990 : ¬w106 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c991 : ¬w106 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c992 : ¬w106 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c993 : (2 * q + 2 ∈ Set.range a) ∨ w106 := c3_34_f993 a hmono q hq (hnd 2 2 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c994 : ¬w107 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c996 : ¬w107 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c997 : ¬w107 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c998 : ¬w108 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w108
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c999 : ¬w108 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w108
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1000 : (2 * q + 3 ∈ Set.range a) ∨ w107 ∨ w108 := c3_34_f1000 a hmono q hq (hnd 2 3 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1001 : ¬w109 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1003 : ¬w109 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1004 : ¬w109 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1005 : ¬w109 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1006 : ¬w110 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1007 : ¬w110 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1008 : ¬w110 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1009 : (2 * q + 4 ∈ Set.range a) ∨ w109 ∨ w110 := c3_34_f1009 a hmono q hq (hnd 2 4 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1010 : ¬w111 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1012 : ¬w111 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1013 : ¬w111 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1014 : ¬w111 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1016 : ¬w112 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1018 : ¬w112 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1019 : ¬w112 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1020 : ¬w113 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w113
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1021 : ¬w113 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w113
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1022 : (2 * q + 5 ∈ Set.range a) ∨ w111 ∨ w112 ∨ w113 := c3_34_f1022 a hmono q hq (hnd 2 5 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1025 : ¬w114 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1026 : ¬w114 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1028 : ¬w114 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1031 : ¬w115 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1032 : ¬w115 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1033 : ¬w115 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1034 : ¬w115 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1035 : ¬w116 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1036 : ¬w116 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1038 : (4 * q + 6 ∈ Set.range a) ∨ w114 ∨ w115 ∨ w116 := c3_34_f1038 a hmono q hq (hnd 4 6 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1041 : ¬w117 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1042 : ¬w117 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1044 : ¬w117 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1049 : ¬w118 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1050 : ¬w118 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1051 : ¬w118 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1053 : ¬w119 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1054 : ¬w119 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1055 : ¬w119 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1056 : ¬w119 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1057 : ¬w120 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1058 : ¬w120 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1059 : (4 * q + 7 ∈ Set.range a) ∨ w117 ∨ w118 ∨ w119 ∨ w120 := c3_34_f1059 a hmono q hq (hnd 4 7 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1062 : ¬w121 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1063 : ¬w121 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1065 : ¬w121 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1071 : ¬w122 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1072 : ¬w122 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1073 : ¬w122 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1076 : ¬w123 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1078 : ¬w123 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1079 : ¬w123 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1081 : ¬w124 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1082 : ¬w124 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1083 : ¬w124 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1084 : (4 * q + 8 ∈ Set.range a) ∨ w121 ∨ w122 ∨ w123 ∨ w124 := c3_34_f1084 a hmono q hq (hnd 4 8 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1090 : ¬w125 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1091 : ¬w125 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1098 : ¬w126 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1099 : ¬w126 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1104 : ¬w127 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1105 : ¬w127 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1107 : ¬w128 ∨ (3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1108 : ¬w128 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1109 : (6 * q + 8 ∈ Set.range a) ∨ w125 ∨ w126 ∨ w127 ∨ w128 := c3_34_f1109 a hmono q hq (hnd 6 8 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c3 c3
  have c1115 : ¬w129 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1116 : ¬w129 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1125 : ¬w130 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1126 : ¬w130 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1133 : ¬w131 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1134 : ¬w131 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1139 : ¬w132 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1140 : ¬w132 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1142 : ¬w133 ∨ (3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1143 : ¬w133 ∨ (3 * q + 6 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1145 : (6 * q + 10 ∈ Set.range a) ∨ w129 ∨ w130 ∨ w131 ∨ w132 ∨ w133 := c3_34_f1145 a hmono q hq (hnd 6 10 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c3 c3
  have c1153 : ¬w134 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1154 : ¬w134 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1155 : ¬w134 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1164 : ¬w135 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1165 : ¬w135 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1166 : ¬w135 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1169 : ¬w136 ∨ (4 * q + 9 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1173 : ¬w136 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1175 : ¬w136 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.2.2
    · exact Or.inl hw
  have c1176 : ¬w137 ∨ (4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1180 : ¬w137 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1181 : ¬w137 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c1182 : ¬w138 ∨ (4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1185 : ¬w138 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1186 : ¬w139 ∨ (4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1188 : (8 * q + 11 ∈ Set.range a) ∨ w134 ∨ w135 ∨ w136 ∨ w137 ∨ w138 ∨ w139 := c3_34_f1188 a hmono q hq (hnd 8 11 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c4 c4
  have c1194 : ¬w140 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1195 : ¬w140 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1196 : ¬w140 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1199 : ¬w141 ∨ (4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1203 : ¬w141 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1205 : ¬w141 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1207 : ¬w142 ∨ (4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1208 : ¬w142 ∨ (4 * q + 9 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1210 : ¬w142 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1212 : ¬w142 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c1215 : ¬w143 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1216 : ¬w143 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1218 : ¬w144 ∨ (4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1219 : (8 * q + 13 ∈ Set.range a) ∨ w140 ∨ w141 ∨ w142 ∨ w143 ∨ w144 := c3_34_f1219 a hmono q hq (hnd 8 13 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c4 c4
  have c1220 : ¬w145 ∨ (6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1221 : ¬w145 ∨ (6 * q + 11 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1222 : ¬w145 ∨ ¬(6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1223 : (12 * q + 20 ∈ Set.range a) ∨ w145 := c3_34_f1223 a hmono q hq (hnd 12 20 (by simp only [cPairs_c3_34, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c5 c5
  exact unsat_core_c3_34
    (1 * q + 0 ∈ Set.range a) (1 * q + 1 ∈ Set.range a) (1 * q + 2 ∈ Set.range a) (1 * q + 3 ∈ Set.range a)
    (2 * q + 1 ∈ Set.range a) (2 * q + 2 ∈ Set.range a) (2 * q + 3 ∈ Set.range a) (2 * q + 4 ∈ Set.range a)
    (2 * q + 5 ∈ Set.range a) (3 * q + 4 ∈ Set.range a) (3 * q + 5 ∈ Set.range a) (3 * q + 6 ∈ Set.range a)
    (4 * q + 3 ∈ Set.range a) (4 * q + 4 ∈ Set.range a) (4 * q + 5 ∈ Set.range a) (4 * q + 6 ∈ Set.range a)
    (4 * q + 7 ∈ Set.range a) (4 * q + 8 ∈ Set.range a) (4 * q + 9 ∈ Set.range a) (6 * q + 6 ∈ Set.range a)
    (6 * q + 7 ∈ Set.range a) (6 * q + 8 ∈ Set.range a) (6 * q + 9 ∈ Set.range a) (6 * q + 10 ∈ Set.range a)
    (6 * q + 11 ∈ Set.range a) (8 * q + 11 ∈ Set.range a) (8 * q + 12 ∈ Set.range a) (8 * q + 13 ∈ Set.range a)
    (8 * q + 14 ∈ Set.range a) (8 * q + 15 ∈ Set.range a) (12 * q + 17 ∈ Set.range a) (12 * q + 20 ∈ Set.range a)
    w105 w106 w107 w108
    w109 w110 w111 w112
    w113 w114 w115 w116
    w117 w118 w119 w120
    w121 w122 w123 w124
    w125 w126 w127 w128
    w129 w130 w131 w132
    w133 w134 w135 w136
    w137 w138 w139 w140
    w141 w142 w143 w144
    w145
    c0 c1 c2 c3 c4 c5 c7 c8 c17 c18 c43 c51 c67 c112 c113 c121
    c122 c128 c129 c133 c162 c163 c168 c175 c177 c303 c310 c334 c441 c727 c728 c732
    c918 c981 c985 c987 c988 c989 c990 c991 c992 c993 c994 c996 c997 c998 c999 c1000
    c1001 c1003 c1004 c1005 c1006 c1007 c1008 c1009 c1010 c1012 c1013 c1014 c1016 c1018 c1019 c1020
    c1021 c1022 c1025 c1026 c1028 c1031 c1032 c1033 c1034 c1035 c1036 c1038 c1041 c1042 c1044 c1049
    c1050 c1051 c1053 c1054 c1055 c1056 c1057 c1058 c1059 c1062 c1063 c1065 c1071 c1072 c1073 c1076
    c1078 c1079 c1081 c1082 c1083 c1084 c1090 c1091 c1098 c1099 c1104 c1105 c1107 c1108 c1109 c1115
    c1116 c1125 c1126 c1133 c1134 c1139 c1140 c1142 c1143 c1145 c1153 c1154 c1155 c1164 c1165 c1166
    c1169 c1173 c1175 c1176 c1180 c1181 c1182 c1185 c1186 c1188 c1194 c1195 c1196 c1199 c1203 c1205
    c1207 c1208 c1210 c1212 c1215 c1216 c1218 c1219 c1220 c1221 c1222 c1223


lemma c3_34_p2_sum : ∑ p ∈ cPairs_c3_34, p.2 = 127 := by decide
lemma c3_34_bounds : ∀ p ∈ cPairs_c3_34, 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 20 := by decide
lemma c3_34_dvd24 : ∀ p ∈ cPairs_c3_34, p.1 ∣ 24 := by decide

end LogUB179C3_34
