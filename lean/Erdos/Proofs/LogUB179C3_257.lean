import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839LogUB64_99

/-!
# Campaign VI `L6` Core `c3_257` (Component of `δ̄_log(A) ≤ 179 / 279`)

Pure-`Prop` used-clause DRAT→Lean proof term — ZERO `decide` on SAT core, ZERO `native_decide`,
ZERO `set_option`, ZERO `sorry`, ZERO custom axioms.
-/

open Finset

namespace LogUB179C3_257

/-- Pairs `(m, i)` in core `c3_257`. -/
def cPairs_c3_257 : Finset (ℕ × ℕ) := {(1,0), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (3,4), (3,5), (4,4), (4,5), (4,6), (4,7), (6,8), (6,9), (6,10), (8,11), (8,13), (12,16)}

private theorem unsat_core_c3_257 (v1 v2 v3 v4 v5 v13 v14 v15 v16 v17 v18 v28 v29 v30 v40 v41 v42 v43 v44 v45 v46 v54 v55 v56 v57 v58 v59 v60 v70 v71 v72 v73 v74 v98 v99 v101 v102 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v131 v132 v133 v134 v135 v136 v137 v138 v139 v140 v141 v142 v143 v144 : Prop)
    (c0 : v1 ∨ v2)
    (c1 : v3 ∨ v4)
    (c2 : v14 ∨ v15)
    (c3 : v29 ∨ v30)
    (c4 : v43 ∨ v44)
    (c5 : v57 ∨ v58)
    (c6 : ¬v1 ∨ ¬v2 ∨ ¬v14)
    (c7 : ¬v1 ∨ ¬v3 ∨ ¬v15 ∨ v2)
    (c8 : ¬v1 ∨ ¬v4 ∨ ¬v16 ∨ v2 ∨ v3)
    (c17 : ¬v2 ∨ ¬v3 ∨ ¬v16)
    (c18 : ¬v2 ∨ ¬v4 ∨ ¬v17 ∨ v3)
    (c42 : ¬v1 ∨ ¬v2 ∨ ¬v3 ∨ ¬v28)
    (c43 : ¬v1 ∨ ¬v2 ∨ ¬v4 ∨ ¬v29 ∨ v3)
    (c51 : ¬v1 ∨ ¬v3 ∨ ¬v4 ∨ ¬v30 ∨ v2)
    (c112 : ¬v14 ∨ ¬v15 ∨ ¬v40)
    (c113 : ¬v14 ∨ ¬v16 ∨ ¬v41 ∨ v15)
    (c114 : ¬v14 ∨ ¬v17 ∨ ¬v42 ∨ v15 ∨ v16)
    (c121 : ¬v15 ∨ ¬v16 ∨ ¬v42)
    (c122 : ¬v15 ∨ ¬v17 ∨ ¬v43 ∨ v16)
    (c123 : ¬v15 ∨ ¬v18 ∨ ¬v44 ∨ v16 ∨ v17)
    (c128 : ¬v16 ∨ ¬v17 ∨ ¬v44)
    (c129 : ¬v16 ∨ ¬v18 ∨ ¬v45 ∨ v17)
    (c133 : ¬v17 ∨ ¬v18 ∨ ¬v46)
    (c163 : ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v56 ∨ v16)
    (c168 : ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v57 ∨ v15)
    (c174 : ¬v15 ∨ ¬v16 ∨ ¬v17 ∨ ¬v58)
    (c175 : ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v59 ∨ v17)
    (c177 : ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v60 ∨ v16)
    (c303 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v72 ∨ v17)
    (c334 : ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v18 ∨ ¬v74 ∨ v15)
    (c441 : ¬v29 ∨ ¬v30 ∨ ¬v58)
    (c714 : ¬v41 ∨ ¬v42 ∨ ¬v70)
    (c715 : ¬v41 ∨ ¬v43 ∨ ¬v71 ∨ v42)
    (c721 : ¬v42 ∨ ¬v43 ∨ ¬v72)
    (c722 : ¬v42 ∨ ¬v44 ∨ ¬v73 ∨ v43)
    (c727 : ¬v43 ∨ ¬v44 ∨ ¬v74)
    (c899 : ¬v41 ∨ ¬v42 ∨ ¬v43 ∨ ¬v98)
    (c900 : ¬v41 ∨ ¬v42 ∨ ¬v44 ∨ ¬v99 ∨ v43)
    (c914 : ¬v42 ∨ ¬v43 ∨ ¬v44 ∨ ¬v101)
    (c978 : ¬v56 ∨ ¬v58 ∨ ¬v99 ∨ v57)
    (c984 : ¬v58 ∨ ¬v59 ∨ ¬v102)
    (c987 : ¬v105 ∨ v1)
    (c988 : ¬v105 ∨ v2)
    (c989 : v14 ∨ v105)
    (c990 : ¬v106 ∨ v1)
    (c991 : ¬v106 ∨ v3)
    (c992 : ¬v106 ∨ ¬v2)
    (c993 : v15 ∨ v106)
    (c994 : ¬v107 ∨ v1)
    (c995 : ¬v107 ∨ v4)
    (c996 : ¬v107 ∨ ¬v2)
    (c997 : ¬v107 ∨ ¬v3)
    (c998 : ¬v108 ∨ v2)
    (c999 : ¬v108 ∨ v3)
    (c1000 : v16 ∨ v107 ∨ v108)
    (c1001 : ¬v109 ∨ v1)
    (c1002 : ¬v109 ∨ v5)
    (c1003 : ¬v109 ∨ ¬v2)
    (c1004 : ¬v109 ∨ ¬v3)
    (c1005 : ¬v109 ∨ ¬v4)
    (c1006 : ¬v110 ∨ v2)
    (c1008 : ¬v110 ∨ ¬v3)
    (c1009 : v17 ∨ v109 ∨ v110)
    (c1012 : ¬v111 ∨ ¬v2)
    (c1013 : ¬v111 ∨ ¬v3)
    (c1014 : ¬v111 ∨ ¬v4)
    (c1016 : ¬v112 ∨ v2)
    (c1019 : ¬v112 ∨ ¬v4)
    (c1020 : ¬v113 ∨ v3)
    (c1021 : ¬v113 ∨ v4)
    (c1022 : v18 ∨ v111 ∨ v112 ∨ v113)
    (c1023 : ¬v114 ∨ v13)
    (c1024 : ¬v114 ∨ v17)
    (c1025 : ¬v114 ∨ ¬v14)
    (c1026 : ¬v114 ∨ ¬v15)
    (c1027 : ¬v114 ∨ ¬v16)
    (c1029 : ¬v115 ∨ v16)
    (c1030 : ¬v115 ∨ ¬v15)
    (c1031 : v41 ∨ v114 ∨ v115)
    (c1033 : ¬v116 ∨ v18)
    (c1035 : ¬v116 ∨ ¬v15)
    (c1036 : ¬v116 ∨ ¬v16)
    (c1037 : ¬v116 ∨ ¬v17)
    (c1039 : ¬v117 ∨ v17)
    (c1040 : ¬v117 ∨ ¬v15)
    (c1041 : ¬v117 ∨ ¬v16)
    (c1042 : ¬v118 ∨ v15)
    (c1043 : ¬v118 ∨ v16)
    (c1044 : v42 ∨ v116 ∨ v117 ∨ v118)
    (c1048 : ¬v119 ∨ ¬v15)
    (c1049 : ¬v119 ∨ ¬v16)
    (c1050 : ¬v119 ∨ ¬v17)
    (c1053 : ¬v120 ∨ v18)
    (c1054 : ¬v120 ∨ ¬v15)
    (c1055 : ¬v120 ∨ ¬v16)
    (c1056 : ¬v120 ∨ ¬v17)
    (c1057 : ¬v121 ∨ v15)
    (c1058 : ¬v121 ∨ v17)
    (c1059 : ¬v121 ∨ ¬v16)
    (c1060 : v43 ∨ v119 ∨ v120 ∨ v121)
    (c1066 : ¬v122 ∨ ¬v29)
    (c1067 : ¬v122 ∨ ¬v30)
    (c1074 : ¬v123 ∨ ¬v29)
    (c1075 : ¬v123 ∨ ¬v30)
    (c1080 : ¬v124 ∨ ¬v29)
    (c1081 : ¬v124 ∨ ¬v30)
    (c1082 : ¬v125 ∨ v28)
    (c1083 : ¬v125 ∨ v30)
    (c1085 : v57 ∨ v122 ∨ v123 ∨ v124 ∨ v125)
    (c1090 : ¬v126 ∨ ¬v28)
    (c1092 : ¬v126 ∨ ¬v30)
    (c1100 : ¬v127 ∨ ¬v28)
    (c1102 : ¬v127 ∨ ¬v30)
    (c1108 : ¬v128 ∨ ¬v28)
    (c1110 : ¬v128 ∨ ¬v30)
    (c1116 : ¬v129 ∨ ¬v30)
    (c1118 : ¬v130 ∨ v29)
    (c1121 : v59 ∨ v126 ∨ v127 ∨ v128 ∨ v129 ∨ v130)
    (c1127 : ¬v131 ∨ ¬v41)
    (c1128 : ¬v131 ∨ ¬v42)
    (c1129 : ¬v131 ∨ ¬v43)
    (c1138 : ¬v132 ∨ ¬v41)
    (c1139 : ¬v132 ∨ ¬v42)
    (c1140 : ¬v132 ∨ ¬v43)
    (c1145 : ¬v133 ∨ v46)
    (c1147 : ¬v133 ∨ ¬v41)
    (c1148 : ¬v133 ∨ ¬v42)
    (c1149 : ¬v133 ∨ ¬v43)
    (c1154 : ¬v134 ∨ ¬v41)
    (c1155 : ¬v134 ∨ ¬v42)
    (c1156 : ¬v134 ∨ ¬v43)
    (c1158 : ¬v135 ∨ v41)
    (c1160 : ¬v135 ∨ ¬v42)
    (c1161 : ¬v135 ∨ ¬v43)
    (c1162 : ¬v136 ∨ v42)
    (c1163 : ¬v136 ∨ v43)
    (c1164 : v72 ∨ v131 ∨ v132 ∨ v133 ∨ v134 ∨ v135 ∨ v136)
    (c1168 : ¬v137 ∨ ¬v41)
    (c1169 : ¬v137 ∨ ¬v42)
    (c1170 : ¬v137 ∨ ¬v43)
    (c1177 : ¬v138 ∨ ¬v41)
    (c1178 : ¬v138 ∨ ¬v42)
    (c1179 : ¬v138 ∨ ¬v43)
    (c1183 : ¬v139 ∨ v41)
    (c1185 : ¬v139 ∨ ¬v42)
    (c1186 : ¬v139 ∨ ¬v43)
    (c1189 : ¬v140 ∨ v42)
    (c1190 : ¬v140 ∨ v45)
    (c1191 : ¬v140 ∨ ¬v43)
    (c1192 : ¬v140 ∨ ¬v44)
    (c1193 : ¬v141 ∨ v43)
    (c1194 : ¬v141 ∨ v44)
    (c1195 : v74 ∨ v137 ∨ v138 ∨ v139 ∨ v140 ∨ v141)
    (c1196 : ¬v142 ∨ v54)
    (c1197 : ¬v142 ∨ v60)
    (c1198 : ¬v142 ∨ ¬v55)
    (c1199 : ¬v142 ∨ ¬v56)
    (c1200 : ¬v142 ∨ ¬v57)
    (c1201 : ¬v142 ∨ ¬v58)
    (c1202 : ¬v142 ∨ ¬v59)
    (c1203 : ¬v143 ∨ v55)
    (c1204 : ¬v143 ∨ v59)
    (c1205 : ¬v143 ∨ ¬v56)
    (c1206 : ¬v143 ∨ ¬v57)
    (c1207 : ¬v143 ∨ ¬v58)
    (c1208 : ¬v144 ∨ v56)
    (c1209 : ¬v144 ∨ v58)
    (c1210 : ¬v144 ∨ ¬v57)
    (c1211 : v99 ∨ v142 ∨ v143 ∨ v144)
    : False := by
  have lm0 : ¬v29 ∨ v57 := by
    by_cases hpos_0 : ¬v29
    · exact Or.inl hpos_0
    · have h_lm0_0 : v29 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm0_1
      have u_lm0_0 : v58 := (c5.elim (fun hl => ((h_lm0_1 hl)).elim) (fun r_0 => r_0))
      have u_lm0_1 : ¬v30 := (c441.elim (fun hl => ((hl h_lm0_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm0_0)).elim))))
      have u_lm0_2 : ¬v122 := (c1066.elim id (fun r_0 => ((r_0 h_lm0_0)).elim))
      have u_lm0_3 : ¬v123 := (c1074.elim id (fun r_0 => ((r_0 h_lm0_0)).elim))
      have u_lm0_4 : ¬v124 := (c1080.elim id (fun r_0 => ((r_0 h_lm0_0)).elim))
      have u_lm0_5 : ¬v125 := (c1083.elim id (fun r_0 => ((u_lm0_1 r_0)).elim))
      exact (c1085.elim (fun hl => ((h_lm0_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm0_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm0_3 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm0_4 hl)).elim) (fun r_3 => (u_lm0_5 r_3)))))))))
  have lm1 : ¬v121 ∨ ¬v43 := by
    by_cases hpos_0 : ¬v121
    · exact Or.inl hpos_0
    · have h_lm1_0 : v121 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm1_1
      have u_lm1_0 : v15 := (c1057.elim (fun hl => ((hl h_lm1_0)).elim) (fun r_0 => r_0))
      have u_lm1_1 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_2 : ¬v115 := (c1030.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_3 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm1_1 hl)).elim) (fun r_1 => (u_lm1_2 r_1)))).elim))
      have u_lm1_4 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_5 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_6 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_7 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm1_0)).elim))
      have u_lm1_8 : v17 := (c1058.elim (fun hl => ((hl h_lm1_0)).elim) (fun r_0 => r_0))
      have u_lm1_9 : v16 := (c122.elim (fun hl => ((hl u_lm1_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm1_8)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm1_1)).elim) (fun r_2 => r_2))))))
      exact (c1059.elim (fun hl => ((hl h_lm1_0)).elim) (fun r_0 => (r_0 u_lm1_9)))
  have lm2 : ¬v17 ∨ ¬v42 ∨ ¬v141 := by
    by_cases hpos_0 : ¬v17
    · exact Or.inl hpos_0
    · have h_lm2_0 : v17 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v42
      · exact Or.inl hpos_1
      · have h_lm2_1 : v42 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm2_2
        have u_lm2_0 : ¬v116 := (c1037.elim id (fun r_0 => ((r_0 h_lm2_0)).elim))
        have u_lm2_1 : ¬v119 := (c1050.elim id (fun r_0 => ((r_0 h_lm2_0)).elim))
        have u_lm2_2 : ¬v120 := (c1056.elim id (fun r_0 => ((r_0 h_lm2_0)).elim))
        have u_lm2_3 : ¬v131 := (c1128.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_4 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_5 : ¬v133 := (c1148.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_6 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_7 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_8 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_9 : ¬v138 := (c1178.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_10 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 h_lm2_1)).elim))
        have u_lm2_11 : v43 := (c1193.elim (fun hl => ((hl h_lm2_2)).elim) (fun r_0 => r_0))
        have u_lm2_12 : ¬v72 := (c721.elim (fun hl => ((hl h_lm2_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm2_11)).elim) (fun r_1 => r_1))))
        have u_lm2_13 : v136 := (c1164.elim (fun hl => ((u_lm2_12 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm2_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm2_4 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm2_5 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm2_6 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm2_7 hl)).elim) (fun r_5 => r_5))))))))))))
        have u_lm2_14 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm2_11)).elim))
        have u_lm2_15 : v44 := (c1194.elim (fun hl => ((hl h_lm2_2)).elim) (fun r_0 => r_0))
        have u_lm2_16 : ¬v16 := (c128.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm2_0)).elim) (fun r_1 => (r_1 u_lm2_15)))).elim))
        have u_lm2_17 : ¬v15 := (c122.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm2_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm2_11)).elim) (fun r_2 => (u_lm2_16 r_2)))))).elim))
        have u_lm2_18 : v14 := (c2.elim id (fun r_0 => ((u_lm2_17 r_0)).elim))
        exact (c114.elim (fun hl => ((hl u_lm2_18)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm2_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm2_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm2_17 hl)).elim) (fun r_3 => (u_lm2_16 r_3)))))))))
  have lm3 : ¬v106 ∨ v16 := by
    by_cases hpos_0 : ¬v106
    · exact Or.inl hpos_0
    · have h_lm3_0 : v106 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm3_1
      have u_lm3_0 : v1 := (c990.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_0 => r_0))
      have u_lm3_1 : v3 := (c991.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_0 => r_0))
      have u_lm3_2 : ¬v2 := (c992.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_0 => r_0))
      have u_lm3_3 : ¬v15 := (c7.elim (fun hl => ((hl u_lm3_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm3_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm3_2 r_2)).elim))))))
      have u_lm3_4 : v14 := (c2.elim id (fun r_0 => ((u_lm3_3 r_0)).elim))
      have u_lm3_5 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm3_2 r_0)).elim))
      have u_lm3_6 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm3_1)).elim))
      have u_lm3_7 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm3_2 r_0)).elim))
      exact (c1000.elim (fun hl => ((h_lm3_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm3_6 hl)).elim) (fun r_1 => (u_lm3_7 r_1)))))
  have lm4 : ¬v107 ∨ v17 := by
    by_cases hpos_0 : ¬v107
    · exact Or.inl hpos_0
    · have h_lm4_0 : v107 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm4_1
      have u_lm4_0 : v1 := (c994.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
      have u_lm4_1 : v4 := (c995.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
      have u_lm4_2 : ¬v2 := (c996.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
      have u_lm4_3 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm4_2 r_0)).elim))
      have u_lm4_4 : v14 := (c989.elim id (fun r_0 => ((u_lm4_3 r_0)).elim))
      have u_lm4_5 : ¬v3 := (c997.elim (fun hl => ((hl h_lm4_0)).elim) (fun r_0 => r_0))
      have u_lm4_6 : ¬v16 := (c8.elim (fun hl => ((hl u_lm4_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm4_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((u_lm4_2 hl)).elim) (fun r_3 => (u_lm4_5 r_3)))).elim))))))
      have u_lm4_7 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm4_5 r_0)).elim))
      have u_lm4_8 : v15 := (c993.elim id (fun r_0 => ((u_lm4_7 r_0)).elim))
      have u_lm4_9 : ¬v40 := (c112.elim (fun hl => ((hl u_lm4_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm4_8)).elim) (fun r_1 => r_1))))
      have u_lm4_10 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm4_2 r_0)).elim))
      have u_lm4_11 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm4_1)).elim))
      have u_lm4_12 : ¬v110 := (c1006.elim id (fun r_0 => ((u_lm4_2 r_0)).elim))
      exact (c1009.elim (fun hl => ((h_lm4_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm4_11 hl)).elim) (fun r_1 => (u_lm4_12 r_1)))))
  have lm5 : ¬v108 ∨ v17 := by
    by_cases hpos_0 : ¬v108
    · exact Or.inl hpos_0
    · have h_lm5_0 : v108 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm5_1
      have u_lm5_0 : v2 := (c998.elim (fun hl => ((hl h_lm5_0)).elim) (fun r_0 => r_0))
      have u_lm5_1 : ¬v106 := (c992.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
      have u_lm5_2 : v15 := (c993.elim id (fun r_0 => ((u_lm5_1 r_0)).elim))
      have u_lm5_3 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
      have u_lm5_4 : v3 := (c999.elim (fun hl => ((hl h_lm5_0)).elim) (fun r_0 => r_0))
      have u_lm5_5 : ¬v16 := (c17.elim (fun hl => ((hl u_lm5_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm5_4)).elim) (fun r_1 => r_1))))
      have u_lm5_6 : ¬v109 := (c1003.elim id (fun r_0 => ((r_0 u_lm5_0)).elim))
      have u_lm5_7 : ¬v110 := (c1008.elim id (fun r_0 => ((r_0 u_lm5_4)).elim))
      exact (c1009.elim (fun hl => ((h_lm5_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm5_6 hl)).elim) (fun r_1 => (u_lm5_7 r_1)))))
  have lm6 : ¬v42 ∨ ¬v141 := by
    by_cases hpos_0 : ¬v42
    · exact Or.inl hpos_0
    · have h_lm6_0 : v42 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm6_1
      have u_lm6_0 : ¬v131 := (c1128.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_1 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_2 : ¬v133 := (c1148.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_3 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_4 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_5 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_6 : ¬v138 := (c1178.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_7 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 h_lm6_0)).elim))
      have u_lm6_8 : v43 := (c1193.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_0 => r_0))
      have u_lm6_9 : ¬v72 := (c721.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_8)).elim) (fun r_1 => r_1))))
      have u_lm6_10 : v136 := (c1164.elim (fun hl => ((u_lm6_9 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm6_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm6_1 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm6_2 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm6_3 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm6_4 hl)).elim) (fun r_5 => r_5))))))))))))
      have u_lm6_11 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm6_8)).elim))
      have u_lm6_12 : v44 := (c1194.elim (fun hl => ((hl h_lm6_1)).elim) (fun r_0 => r_0))
      have u_lm6_13 : ¬v74 := (c727.elim (fun hl => ((hl u_lm6_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_12)).elim) (fun r_1 => r_1))))
      have u_lm6_14 : ¬v101 := (c914.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_8)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm6_12)).elim) (fun r_2 => r_2))))))
      have u_lm6_15 : ¬v121 := (lm1.elim id (fun r_0 => ((r_0 u_lm6_8)).elim))
      have u_lm6_16 : ¬v17 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_1 => (r_1 h_lm6_1)))).elim))
      have u_lm6_17 : ¬v114 := (c1024.elim id (fun r_0 => ((u_lm6_16 r_0)).elim))
      have u_lm6_18 : ¬v117 := (c1039.elim id (fun r_0 => ((u_lm6_16 r_0)).elim))
      have u_lm6_19 : ¬v107 := (lm4.elim id (fun r_0 => ((u_lm6_16 r_0)).elim))
      have u_lm6_20 : ¬v108 := (lm5.elim id (fun r_0 => ((u_lm6_16 r_0)).elim))
      have u_lm6_21 : v16 := (c1000.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm6_19 hl)).elim) (fun r_1 => (u_lm6_20 r_1)))).elim))
      have u_lm6_22 : ¬v15 := (c121.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm6_21)).elim) (fun r_1 => (r_1 h_lm6_0)))).elim))
      have u_lm6_23 : v14 := (c2.elim id (fun r_0 => ((u_lm6_22 r_0)).elim))
      have u_lm6_24 : ¬v41 := (c113.elim (fun hl => ((hl u_lm6_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm6_21)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm6_22 r_2)).elim))))))
      have u_lm6_25 : v106 := (c993.elim (fun hl => ((u_lm6_22 hl)).elim) (fun r_0 => r_0))
      have u_lm6_26 : v1 := (c990.elim (fun hl => ((hl u_lm6_25)).elim) (fun r_0 => r_0))
      have u_lm6_27 : ¬v2 := (c6.elim (fun hl => ((hl u_lm6_26)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm6_23)).elim))))
      have u_lm6_28 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm6_27 r_0)).elim))
      have u_lm6_29 : v3 := (c991.elim (fun hl => ((hl u_lm6_25)).elim) (fun r_0 => r_0))
      have u_lm6_30 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm6_29)).elim))
      have u_lm6_31 : ¬v110 := (c1006.elim id (fun r_0 => ((u_lm6_27 r_0)).elim))
      exact (c1009.elim (fun hl => ((u_lm6_16 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm6_30 hl)).elim) (fun r_1 => (u_lm6_31 r_1)))))
  have lm7 : ¬v109 := by
    intro h_lm7_0
    have u_lm7_0 : v1 := (c1001.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
    have u_lm7_1 : v5 := (c1002.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
    have u_lm7_2 : ¬v2 := (c1003.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
    have u_lm7_3 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm7_2 r_0)).elim))
    have u_lm7_4 : v14 := (c989.elim id (fun r_0 => ((u_lm7_3 r_0)).elim))
    have u_lm7_5 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm7_2 r_0)).elim))
    have u_lm7_6 : ¬v3 := (c1004.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => r_0))
    have u_lm7_7 : v4 := (c1.elim (fun hl => ((u_lm7_6 hl)).elim) (fun r_0 => r_0))
    exact (c1005.elim (fun hl => ((hl h_lm7_0)).elim) (fun r_0 => (r_0 u_lm7_7)))
  have lm8 : ¬v15 ∨ v17 ∨ ¬v16 ∨ ¬v59 := by
    by_cases hpos_0 : ¬v15
    · exact Or.inl hpos_0
    · have h_lm8_0 : v15 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v17
      · exact Or.inl hpos_1
      · have h_lm8_1 : ¬v17 := hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v16
        · exact Or.inl hpos_2
        · have h_lm8_2 : v16 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm8_3
          have u_lm8_0 : ¬v42 := (c121.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm8_2)).elim) (fun r_1 => r_1))))
          have u_lm8_1 : ¬v18 := (c175.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm8_2)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl h_lm8_3)).elim) (fun r_3 => (h_lm8_1 r_3)))).elim))))))
          have u_lm8_2 : ¬v114 := (c1024.elim id (fun r_0 => ((h_lm8_1 r_0)).elim))
          have u_lm8_3 : ¬v115 := (c1030.elim id (fun r_0 => ((r_0 h_lm8_0)).elim))
          have u_lm8_4 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm8_2 hl)).elim) (fun r_1 => (u_lm8_3 r_1)))).elim))
          have u_lm8_5 : ¬v116 := (c1033.elim id (fun r_0 => ((u_lm8_1 r_0)).elim))
          have u_lm8_6 : ¬v117 := (c1039.elim id (fun r_0 => ((h_lm8_1 r_0)).elim))
          have u_lm8_7 : v118 := (c1044.elim (fun hl => ((u_lm8_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_6 hl)).elim) (fun r_2 => r_2))))))
          have u_lm8_8 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 h_lm8_0)).elim))
          have u_lm8_9 : ¬v120 := (c1053.elim id (fun r_0 => ((u_lm8_1 r_0)).elim))
          have u_lm8_10 : ¬v121 := (c1058.elim id (fun r_0 => ((h_lm8_1 r_0)).elim))
          have u_lm8_11 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm8_8 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_9 hl)).elim) (fun r_2 => (u_lm8_10 r_2)))))).elim))
          have u_lm8_12 : ¬v71 := (c715.elim (fun hl => ((hl u_lm8_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm8_11)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm8_0 r_2)).elim))))))
          have u_lm8_13 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_14 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_15 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_16 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_17 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm8_11)).elim))
          have u_lm8_18 : ¬v136 := (c1162.elim id (fun r_0 => ((u_lm8_0 r_0)).elim))
          have u_lm8_19 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm8_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_14 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm8_15 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm8_16 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm8_17 hl)).elim) (fun r_5 => (u_lm8_18 r_5)))))))))))).elim))
          have u_lm8_20 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_21 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm8_4)).elim))
          have u_lm8_22 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm8_11)).elim))
          have u_lm8_23 : ¬v140 := (c1189.elim id (fun r_0 => ((u_lm8_0 r_0)).elim))
          have u_lm8_24 : ¬v142 := (c1202.elim id (fun r_0 => ((r_0 h_lm8_3)).elim))
          have u_lm8_25 : ¬v107 := (lm4.elim id (fun r_0 => ((h_lm8_1 r_0)).elim))
          have u_lm8_26 : ¬v108 := (lm5.elim id (fun r_0 => ((h_lm8_1 r_0)).elim))
          have u_lm8_27 : ¬v109 := lm7
          have u_lm8_28 : v110 := (c1009.elim (fun hl => ((h_lm8_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_27 hl)).elim) (fun r_1 => r_1))))
          have u_lm8_29 : v2 := (c1006.elim (fun hl => ((hl u_lm8_28)).elim) (fun r_0 => r_0))
          have u_lm8_30 : ¬v3 := (c17.elim (fun hl => ((hl u_lm8_29)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm8_2)).elim))))
          have u_lm8_31 : v4 := (c1.elim (fun hl => ((u_lm8_30 hl)).elim) (fun r_0 => r_0))
          have u_lm8_32 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm8_30 r_0)).elim))
          have u_lm8_33 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm8_29)).elim))
          have u_lm8_34 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm8_31)).elim))
          have u_lm8_35 : ¬v113 := (c1020.elim id (fun r_0 => ((u_lm8_30 r_0)).elim))
          exact (c1022.elim (fun hl => ((u_lm8_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_33 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm8_34 hl)).elim) (fun r_2 => (u_lm8_35 r_2)))))))
  have lm9 : ¬v16 ∨ ¬v141 ∨ ¬v59 := by
    by_cases hpos_0 : ¬v16
    · exact Or.inl hpos_0
    · have h_lm9_0 : v16 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v141
      · exact Or.inl hpos_1
      · have h_lm9_1 : v141 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm9_2
        have u_lm9_0 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_1 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_2 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_3 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_4 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_5 : ¬v121 := (c1059.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_6 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm9_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm9_4 hl)).elim) (fun r_2 => (u_lm9_5 r_2)))))).elim))
        have u_lm9_7 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_8 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_9 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_10 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_11 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_12 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_13 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_14 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_15 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm9_6)).elim))
        have u_lm9_16 : v44 := (c1194.elim (fun hl => ((hl h_lm9_1)).elim) (fun r_0 => r_0))
        have u_lm9_17 : ¬v17 := (c128.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm9_16)).elim))))
        have u_lm9_18 : ¬v74 := (c727.elim (fun hl => ((hl u_lm9_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm9_16)).elim) (fun r_1 => r_1))))
        have u_lm9_19 : ¬v142 := (c1202.elim id (fun r_0 => ((r_0 h_lm9_2)).elim))
        have u_lm9_20 : ¬v107 := (lm4.elim id (fun r_0 => ((u_lm9_17 r_0)).elim))
        have u_lm9_21 : ¬v108 := (lm5.elim id (fun r_0 => ((u_lm9_17 r_0)).elim))
        have u_lm9_22 : ¬v42 := (lm6.elim id (fun r_0 => ((r_0 h_lm9_1)).elim))
        have u_lm9_23 : v118 := (c1044.elim (fun hl => ((u_lm9_22 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm9_1 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm9_2 hl)).elim) (fun r_2 => r_2))))))
        have u_lm9_24 : v15 := (c1042.elim (fun hl => ((hl u_lm9_23)).elim) (fun r_0 => r_0))
        exact (lm8.elim (fun hl => ((hl u_lm9_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm9_17 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_2 => (r_2 h_lm9_2)))))))
  have lm10 : ¬v141 ∨ ¬v59 := by
    by_cases hpos_0 : ¬v141
    · exact Or.inl hpos_0
    · have h_lm10_0 : v141 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm10_1
      have u_lm10_0 : v43 := (c1193.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_0 => r_0))
      have u_lm10_1 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_2 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_3 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_4 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_5 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_6 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_7 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_8 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_9 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_10 : v44 := (c1194.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_0 => r_0))
      have u_lm10_11 : ¬v74 := (c727.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_10)).elim) (fun r_1 => r_1))))
      have u_lm10_12 : ¬v142 := (c1202.elim id (fun r_0 => ((r_0 h_lm10_1)).elim))
      have u_lm10_13 : ¬v121 := (lm1.elim id (fun r_0 => ((r_0 u_lm10_0)).elim))
      have u_lm10_14 : ¬v42 := (lm6.elim id (fun r_0 => ((r_0 h_lm10_0)).elim))
      have u_lm10_15 : ¬v136 := (c1162.elim id (fun r_0 => ((u_lm10_14 r_0)).elim))
      have u_lm10_16 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm10_1 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm10_2 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm10_3 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm10_4 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm10_5 hl)).elim) (fun r_5 => (u_lm10_15 r_5)))))))))))).elim))
      have u_lm10_17 : ¬v109 := lm7
      have u_lm10_18 : ¬v16 := (lm9.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_1 => (r_1 h_lm10_1)))).elim))
      have u_lm10_19 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm10_18 r_0)).elim))
      have u_lm10_20 : ¬v118 := (c1043.elim id (fun r_0 => ((u_lm10_18 r_0)).elim))
      have u_lm10_21 : ¬v106 := (lm3.elim id (fun r_0 => ((u_lm10_18 r_0)).elim))
      have u_lm10_22 : v15 := (c993.elim id (fun r_0 => ((u_lm10_21 r_0)).elim))
      have u_lm10_23 : ¬v17 := (c122.elim (fun hl => ((hl u_lm10_22)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_2 => (u_lm10_18 r_2)))).elim))))
      have u_lm10_24 : ¬v18 := (c123.elim (fun hl => ((hl u_lm10_22)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl u_lm10_10)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm10_18 hl)).elim) (fun r_3 => (u_lm10_23 r_3)))))).elim))))
      have u_lm10_25 : v110 := (c1009.elim (fun hl => ((u_lm10_23 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm10_17 hl)).elim) (fun r_1 => r_1))))
      have u_lm10_26 : v2 := (c1006.elim (fun hl => ((hl u_lm10_25)).elim) (fun r_0 => r_0))
      have u_lm10_27 : ¬v107 := (c996.elim id (fun r_0 => ((r_0 u_lm10_26)).elim))
      have u_lm10_28 : v108 := (c1000.elim (fun hl => ((u_lm10_18 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm10_27 hl)).elim) (fun r_1 => r_1))))
      exact (lm5.elim (fun hl => ((hl u_lm10_28)).elim) (fun r_0 => (u_lm10_23 r_0)))
  have lm11 : v17 ∨ v16 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm11_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      by_contra h_lm11_1
      have u_lm11_0 : ¬v114 := (c1024.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
      have u_lm11_1 : ¬v115 := (c1029.elim id (fun r_0 => ((h_lm11_1 r_0)).elim))
      have u_lm11_2 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_0 hl)).elim) (fun r_1 => (u_lm11_1 r_1)))).elim))
      have u_lm11_3 : ¬v117 := (c1039.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
      have u_lm11_4 : ¬v118 := (c1043.elim id (fun r_0 => ((h_lm11_1 r_0)).elim))
      have u_lm11_5 : ¬v121 := (c1058.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
      have u_lm11_6 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_7 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_8 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_9 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_10 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_11 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm11_2)).elim))
      have u_lm11_12 : ¬v106 := (lm3.elim id (fun r_0 => ((h_lm11_1 r_0)).elim))
      have u_lm11_13 : v15 := (c993.elim id (fun r_0 => ((u_lm11_12 r_0)).elim))
      have u_lm11_14 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
      have u_lm11_15 : v42 := (c1044.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_3 hl)).elim) (fun r_2 => (u_lm11_4 r_2)))))).elim))
      have u_lm11_16 : ¬v70 := (c714.elim (fun hl => ((hl u_lm11_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_15)).elim) (fun r_1 => r_1))))
      have u_lm11_17 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
      have u_lm11_18 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm11_13)).elim))
      have u_lm11_19 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm11_17 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_18 hl)).elim) (fun r_2 => (u_lm11_5 r_2)))))).elim))
      have u_lm11_20 : ¬v72 := (c721.elim (fun hl => ((hl u_lm11_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_19)).elim) (fun r_1 => r_1))))
      have u_lm11_21 : ¬v98 := (c899.elim (fun hl => ((hl u_lm11_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_15)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm11_19)).elim) (fun r_2 => r_2))))))
      have u_lm11_22 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm11_15)).elim))
      have u_lm11_23 : v136 := (c1164.elim (fun hl => ((u_lm11_20 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm11_7 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm11_8 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm11_9 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm11_22 hl)).elim) (fun r_5 => r_5))))))))))))
      have u_lm11_24 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 u_lm11_15)).elim))
      have u_lm11_25 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm11_19)).elim))
      have u_lm11_26 : ¬v107 := (lm4.elim id (fun r_0 => ((h_lm11_0 r_0)).elim))
      have u_lm11_27 : v108 := (c1000.elim (fun hl => ((h_lm11_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_26 hl)).elim) (fun r_1 => r_1))))
      exact (lm5.elim (fun hl => ((hl u_lm11_27)).elim) (fun r_0 => (h_lm11_0 r_0)))
  have lm12 : v16 ∨ ¬v144 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm12_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      intro h_lm12_1
      have u_lm12_0 : ¬v115 := (c1029.elim id (fun r_0 => ((h_lm12_0 r_0)).elim))
      have u_lm12_1 : ¬v118 := (c1043.elim id (fun r_0 => ((h_lm12_0 r_0)).elim))
      have u_lm12_2 : v56 := (c1208.elim (fun hl => ((hl h_lm12_1)).elim) (fun r_0 => r_0))
      have u_lm12_3 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 u_lm12_2)).elim))
      have u_lm12_4 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 u_lm12_2)).elim))
      have u_lm12_5 : v58 := (c1209.elim (fun hl => ((hl h_lm12_1)).elim) (fun r_0 => r_0))
      have u_lm12_6 : ¬v57 := (c1210.elim (fun hl => ((hl h_lm12_1)).elim) (fun r_0 => r_0))
      have u_lm12_7 : ¬v99 := (c978.elim (fun hl => ((hl u_lm12_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm12_6 r_2)).elim))))))
      have u_lm12_8 : ¬v29 := (lm0.elim id (fun r_0 => ((u_lm12_6 r_0)).elim))
      have u_lm12_9 : v30 := (c3.elim (fun hl => ((u_lm12_8 hl)).elim) (fun r_0 => r_0))
      have u_lm12_10 : ¬v122 := (c1067.elim id (fun r_0 => ((r_0 u_lm12_9)).elim))
      have u_lm12_11 : ¬v123 := (c1075.elim id (fun r_0 => ((r_0 u_lm12_9)).elim))
      have u_lm12_12 : ¬v124 := (c1081.elim id (fun r_0 => ((r_0 u_lm12_9)).elim))
      have u_lm12_13 : v125 := (c1085.elim (fun hl => ((u_lm12_6 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm12_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm12_11 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm12_12 hl)).elim) (fun r_3 => r_3))))))))
      have u_lm12_14 : v28 := (c1082.elim (fun hl => ((hl u_lm12_13)).elim) (fun r_0 => r_0))
      have u_lm12_15 : ¬v126 := (c1090.elim id (fun r_0 => ((r_0 u_lm12_14)).elim))
      have u_lm12_16 : ¬v127 := (c1100.elim id (fun r_0 => ((r_0 u_lm12_14)).elim))
      have u_lm12_17 : ¬v128 := (c1108.elim id (fun r_0 => ((r_0 u_lm12_14)).elim))
      have u_lm12_18 : ¬v129 := (c1116.elim id (fun r_0 => ((r_0 u_lm12_9)).elim))
      have u_lm12_19 : ¬v130 := (c1118.elim id (fun r_0 => ((u_lm12_8 r_0)).elim))
      have u_lm12_20 : v59 := (c1121.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_15 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm12_16 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm12_17 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm12_18 hl)).elim) (fun r_4 => (u_lm12_19 r_4)))))))))).elim))
      have u_lm12_21 : ¬v102 := (c984.elim (fun hl => ((hl u_lm12_5)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_20)).elim) (fun r_1 => r_1))))
      have u_lm12_22 : ¬v106 := (lm3.elim id (fun r_0 => ((h_lm12_0 r_0)).elim))
      have u_lm12_23 : v15 := (c993.elim id (fun r_0 => ((u_lm12_22 r_0)).elim))
      have u_lm12_24 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm12_23)).elim))
      have u_lm12_25 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_24 hl)).elim) (fun r_1 => (u_lm12_0 r_1)))).elim))
      have u_lm12_26 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm12_23)).elim))
      have u_lm12_27 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm12_23)).elim))
      have u_lm12_28 : v42 := (c1044.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm12_26 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm12_27 hl)).elim) (fun r_2 => (u_lm12_1 r_2)))))).elim))
      have u_lm12_29 : ¬v70 := (c714.elim (fun hl => ((hl u_lm12_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_28)).elim) (fun r_1 => r_1))))
      have u_lm12_30 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm12_23)).elim))
      have u_lm12_31 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm12_23)).elim))
      have u_lm12_32 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_33 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_34 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_35 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_36 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm12_28)).elim))
      have u_lm12_37 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_38 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm12_25)).elim))
      have u_lm12_39 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 u_lm12_28)).elim))
      have u_lm12_40 : ¬v141 := (lm6.elim (fun hl => ((hl u_lm12_28)).elim) (fun r_0 => r_0))
      have u_lm12_41 : ¬v109 := lm7
      have u_lm12_42 : v17 := (lm11.elim id (fun r_0 => ((h_lm12_0 r_0)).elim))
      have u_lm12_43 : ¬v43 := (c122.elim (fun hl => ((hl u_lm12_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_42)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm12_0 r_2)).elim))))))
      have u_lm12_44 : v44 := (c4.elim (fun hl => ((u_lm12_43 hl)).elim) (fun r_0 => r_0))
      have u_lm12_45 : ¬v14 := (c163.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm12_23)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm12_42)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm12_2)).elim) (fun r_3 => (h_lm12_0 r_3)))))))).elim))
      have u_lm12_46 : ¬v73 := (c722.elim (fun hl => ((hl u_lm12_28)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_44)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm12_43 r_2)).elim))))))
      have u_lm12_47 : v105 := (c989.elim (fun hl => ((u_lm12_45 hl)).elim) (fun r_0 => r_0))
      have u_lm12_48 : v1 := (c987.elim (fun hl => ((hl u_lm12_47)).elim) (fun r_0 => r_0))
      have u_lm12_49 : v2 := (c988.elim (fun hl => ((hl u_lm12_47)).elim) (fun r_0 => r_0))
      have u_lm12_50 : ¬v3 := (c42.elim (fun hl => ((hl u_lm12_48)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_49)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm12_14)).elim))))))
      have u_lm12_51 : v4 := (c1.elim (fun hl => ((u_lm12_50 hl)).elim) (fun r_0 => r_0))
      exact (c18.elim (fun hl => ((hl u_lm12_49)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_51)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm12_42)).elim) (fun r_2 => (u_lm12_50 r_2)))))))
  have lm13 : ¬v17 ∨ ¬v144 := by
    by_cases hpos_0 : ¬v17
    · exact Or.inl hpos_0
    · have h_lm13_0 : v17 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm13_1
      have u_lm13_0 : ¬v116 := (c1037.elim id (fun r_0 => ((r_0 h_lm13_0)).elim))
      have u_lm13_1 : ¬v119 := (c1050.elim id (fun r_0 => ((r_0 h_lm13_0)).elim))
      have u_lm13_2 : ¬v120 := (c1056.elim id (fun r_0 => ((r_0 h_lm13_0)).elim))
      have u_lm13_3 : v56 := (c1208.elim (fun hl => ((hl h_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_4 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 u_lm13_3)).elim))
      have u_lm13_5 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 u_lm13_3)).elim))
      have u_lm13_6 : v58 := (c1209.elim (fun hl => ((hl h_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_7 : ¬v57 := (c1210.elim (fun hl => ((hl h_lm13_1)).elim) (fun r_0 => r_0))
      have u_lm13_8 : ¬v99 := (c978.elim (fun hl => ((hl u_lm13_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_6)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm13_7 r_2)).elim))))))
      have u_lm13_9 : ¬v29 := (lm0.elim id (fun r_0 => ((u_lm13_7 r_0)).elim))
      have u_lm13_10 : v30 := (c3.elim (fun hl => ((u_lm13_9 hl)).elim) (fun r_0 => r_0))
      have u_lm13_11 : ¬v122 := (c1067.elim id (fun r_0 => ((r_0 u_lm13_10)).elim))
      have u_lm13_12 : ¬v123 := (c1075.elim id (fun r_0 => ((r_0 u_lm13_10)).elim))
      have u_lm13_13 : ¬v124 := (c1081.elim id (fun r_0 => ((r_0 u_lm13_10)).elim))
      have u_lm13_14 : v125 := (c1085.elim (fun hl => ((u_lm13_7 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm13_11 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_12 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm13_13 hl)).elim) (fun r_3 => r_3))))))))
      have u_lm13_15 : v28 := (c1082.elim (fun hl => ((hl u_lm13_14)).elim) (fun r_0 => r_0))
      have u_lm13_16 : ¬v126 := (c1090.elim id (fun r_0 => ((r_0 u_lm13_15)).elim))
      have u_lm13_17 : ¬v127 := (c1100.elim id (fun r_0 => ((r_0 u_lm13_15)).elim))
      have u_lm13_18 : ¬v128 := (c1108.elim id (fun r_0 => ((r_0 u_lm13_15)).elim))
      have u_lm13_19 : ¬v129 := (c1116.elim id (fun r_0 => ((r_0 u_lm13_10)).elim))
      have u_lm13_20 : ¬v130 := (c1118.elim id (fun r_0 => ((u_lm13_9 r_0)).elim))
      have u_lm13_21 : v59 := (c1121.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm13_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_17 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm13_18 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm13_19 hl)).elim) (fun r_4 => (u_lm13_20 r_4)))))))))).elim))
      have u_lm13_22 : ¬v102 := (c984.elim (fun hl => ((hl u_lm13_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_21)).elim) (fun r_1 => r_1))))
      have u_lm13_23 : ¬v109 := lm7
      have u_lm13_24 : ¬v141 := (lm10.elim id (fun r_0 => ((r_0 u_lm13_21)).elim))
      have u_lm13_25 : v16 := (lm12.elim id (fun r_0 => ((r_0 h_lm13_1)).elim))
      have u_lm13_26 : ¬v44 := (c128.elim (fun hl => ((hl u_lm13_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_1 => r_1))))
      have u_lm13_27 : v43 := (c4.elim id (fun r_0 => ((u_lm13_26 r_0)).elim))
      have u_lm13_28 : ¬v15 := (c174.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm13_25)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_2 => (r_2 u_lm13_6)))))).elim))
      have u_lm13_29 : v14 := (c2.elim id (fun r_0 => ((u_lm13_28 r_0)).elim))
      have u_lm13_30 : ¬v41 := (c113.elim (fun hl => ((hl u_lm13_29)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_25)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm13_28 r_2)).elim))))))
      have u_lm13_31 : v106 := (c993.elim (fun hl => ((u_lm13_28 hl)).elim) (fun r_0 => r_0))
      have u_lm13_32 : v1 := (c990.elim (fun hl => ((hl u_lm13_31)).elim) (fun r_0 => r_0))
      have u_lm13_33 : ¬v2 := (c6.elim (fun hl => ((hl u_lm13_32)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm13_29)).elim))))
      have u_lm13_34 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm13_33 r_0)).elim))
      have u_lm13_35 : v3 := (c991.elim (fun hl => ((hl u_lm13_31)).elim) (fun r_0 => r_0))
      have u_lm13_36 : ¬v4 := (c51.elim (fun hl => ((hl u_lm13_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_35)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm13_10)).elim) (fun r_3 => (u_lm13_33 r_3)))).elim))))))
      have u_lm13_37 : ¬v107 := (c995.elim id (fun r_0 => ((u_lm13_36 r_0)).elim))
      have u_lm13_38 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm13_33 r_0)).elim))
      have u_lm13_39 : ¬v110 := (c1006.elim id (fun r_0 => ((u_lm13_33 r_0)).elim))
      have u_lm13_40 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm13_35)).elim))
      have u_lm13_41 : ¬v112 := (c1016.elim id (fun r_0 => ((u_lm13_33 r_0)).elim))
      have u_lm13_42 : ¬v113 := (c1021.elim id (fun r_0 => ((u_lm13_36 r_0)).elim))
      have u_lm13_43 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm13_40 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_41 hl)).elim) (fun r_2 => (u_lm13_42 r_2)))))).elim))
      have u_lm13_44 : ¬v46 := (c133.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_43)).elim) (fun r_1 => r_1))))
      have u_lm13_45 : ¬v74 := (c334.elim (fun hl => ((hl u_lm13_29)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_25)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm13_43)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm13_28 r_4)).elim))))))))))
      have u_lm13_46 : ¬v114 := (c1025.elim id (fun r_0 => ((r_0 u_lm13_29)).elim))
      have u_lm13_47 : v115 := (c1031.elim (fun hl => ((u_lm13_30 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm13_46 hl)).elim) (fun r_1 => r_1))))
      have u_lm13_48 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm13_25)).elim))
      have u_lm13_49 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm13_28 r_0)).elim))
      have u_lm13_50 : v42 := (c1044.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm13_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_48 hl)).elim) (fun r_2 => (u_lm13_49 r_2)))))).elim))
      have u_lm13_51 : ¬v72 := (c721.elim (fun hl => ((hl u_lm13_50)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_27)).elim) (fun r_1 => r_1))))
      have u_lm13_52 : ¬v121 := (c1057.elim id (fun r_0 => ((u_lm13_28 r_0)).elim))
      have u_lm13_53 : ¬v131 := (c1128.elim id (fun r_0 => ((r_0 u_lm13_50)).elim))
      have u_lm13_54 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm13_50)).elim))
      have u_lm13_55 : ¬v133 := (c1145.elim id (fun r_0 => ((u_lm13_44 r_0)).elim))
      have u_lm13_56 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm13_50)).elim))
      have u_lm13_57 : ¬v135 := (c1158.elim id (fun r_0 => ((u_lm13_30 r_0)).elim))
      have u_lm13_58 : v136 := (c1164.elim (fun hl => ((u_lm13_51 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm13_53 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_54 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm13_55 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm13_56 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm13_57 hl)).elim) (fun r_5 => r_5))))))))))))
      have u_lm13_59 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm13_50)).elim))
      have u_lm13_60 : ¬v138 := (c1178.elim id (fun r_0 => ((r_0 u_lm13_50)).elim))
      have u_lm13_61 : ¬v139 := (c1183.elim id (fun r_0 => ((u_lm13_30 r_0)).elim))
      have u_lm13_62 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm13_27)).elim))
      exact (c1195.elim (fun hl => ((u_lm13_45 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm13_59 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm13_60 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm13_61 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm13_62 hl)).elim) (fun r_4 => (u_lm13_24 r_4)))))))))))
  have lm14 : v17 ∨ ¬v59 ∨ ¬v16 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm14_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v59
      · exact Or.inl hpos_1
      · have h_lm14_1 : v59 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm14_2
        have u_lm14_0 : ¬v114 := (c1024.elim id (fun r_0 => ((h_lm14_0 r_0)).elim))
        have u_lm14_1 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 h_lm14_2)).elim))
        have u_lm14_2 : ¬v117 := (c1039.elim id (fun r_0 => ((h_lm14_0 r_0)).elim))
        have u_lm14_3 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 h_lm14_2)).elim))
        have u_lm14_4 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 h_lm14_2)).elim))
        have u_lm14_5 : ¬v121 := (c1058.elim id (fun r_0 => ((h_lm14_0 r_0)).elim))
        have u_lm14_6 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm14_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm14_4 hl)).elim) (fun r_2 => (u_lm14_5 r_2)))))).elim))
        have u_lm14_7 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_8 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_9 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_10 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_11 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_12 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_13 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_14 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_15 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm14_6)).elim))
        have u_lm14_16 : ¬v142 := (c1202.elim id (fun r_0 => ((r_0 h_lm14_1)).elim))
        have u_lm14_17 : ¬v107 := (lm4.elim id (fun r_0 => ((h_lm14_0 r_0)).elim))
        have u_lm14_18 : ¬v108 := (lm5.elim id (fun r_0 => ((h_lm14_0 r_0)).elim))
        have u_lm14_19 : ¬v109 := lm7
        have u_lm14_20 : v110 := (c1009.elim (fun hl => ((h_lm14_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm14_19 hl)).elim) (fun r_1 => r_1))))
        have u_lm14_21 : v2 := (c1006.elim (fun hl => ((hl u_lm14_20)).elim) (fun r_0 => r_0))
        have u_lm14_22 : ¬v3 := (c17.elim (fun hl => ((hl u_lm14_21)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm14_2)).elim))))
        have u_lm14_23 : v4 := (c1.elim (fun hl => ((u_lm14_22 hl)).elim) (fun r_0 => r_0))
        have u_lm14_24 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm14_22 r_0)).elim))
        have u_lm14_25 : v15 := (c993.elim id (fun r_0 => ((u_lm14_24 r_0)).elim))
        exact (lm8.elim (fun hl => ((hl u_lm14_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((h_lm14_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm14_2)).elim) (fun r_2 => (r_2 h_lm14_1)))))))
  have lm15 : ¬v144 := by
    intro h_lm15_0
    have u_lm15_0 : v56 := (c1208.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_1 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 u_lm15_0)).elim))
    have u_lm15_2 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 u_lm15_0)).elim))
    have u_lm15_3 : v58 := (c1209.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_4 : ¬v57 := (c1210.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_5 : ¬v99 := (c978.elim (fun hl => ((hl u_lm15_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm15_3)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm15_4 r_2)).elim))))))
    have u_lm15_6 : ¬v29 := (lm0.elim id (fun r_0 => ((u_lm15_4 r_0)).elim))
    have u_lm15_7 : v30 := (c3.elim (fun hl => ((u_lm15_6 hl)).elim) (fun r_0 => r_0))
    have u_lm15_8 : ¬v122 := (c1067.elim id (fun r_0 => ((r_0 u_lm15_7)).elim))
    have u_lm15_9 : ¬v123 := (c1075.elim id (fun r_0 => ((r_0 u_lm15_7)).elim))
    have u_lm15_10 : ¬v124 := (c1081.elim id (fun r_0 => ((r_0 u_lm15_7)).elim))
    have u_lm15_11 : v125 := (c1085.elim (fun hl => ((u_lm15_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm15_8 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm15_9 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm15_10 hl)).elim) (fun r_3 => r_3))))))))
    have u_lm15_12 : v28 := (c1082.elim (fun hl => ((hl u_lm15_11)).elim) (fun r_0 => r_0))
    have u_lm15_13 : ¬v126 := (c1090.elim id (fun r_0 => ((r_0 u_lm15_12)).elim))
    have u_lm15_14 : ¬v127 := (c1100.elim id (fun r_0 => ((r_0 u_lm15_12)).elim))
    have u_lm15_15 : ¬v128 := (c1108.elim id (fun r_0 => ((r_0 u_lm15_12)).elim))
    have u_lm15_16 : ¬v129 := (c1116.elim id (fun r_0 => ((r_0 u_lm15_7)).elim))
    have u_lm15_17 : ¬v130 := (c1118.elim id (fun r_0 => ((u_lm15_6 r_0)).elim))
    have u_lm15_18 : v59 := (c1121.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm15_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm15_14 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm15_15 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm15_16 hl)).elim) (fun r_4 => (u_lm15_17 r_4)))))))))).elim))
    have u_lm15_19 : ¬v102 := (c984.elim (fun hl => ((hl u_lm15_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm15_18)).elim) (fun r_1 => r_1))))
    have u_lm15_20 : ¬v109 := lm7
    have u_lm15_21 : ¬v141 := (lm10.elim id (fun r_0 => ((r_0 u_lm15_18)).elim))
    have u_lm15_22 : v16 := (lm12.elim id (fun r_0 => ((r_0 h_lm15_0)).elim))
    have u_lm15_23 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_24 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_25 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_26 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_27 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_28 : ¬v121 := (c1059.elim id (fun r_0 => ((r_0 u_lm15_22)).elim))
    have u_lm15_29 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm15_26 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm15_27 hl)).elim) (fun r_2 => (u_lm15_28 r_2)))))).elim))
    have u_lm15_30 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_31 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_32 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_33 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_34 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_35 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_36 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_37 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_38 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm15_29)).elim))
    have u_lm15_39 : v74 := (c1195.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm15_35 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm15_36 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm15_37 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm15_38 hl)).elim) (fun r_4 => (u_lm15_21 r_4)))))))))).elim))
    have u_lm15_40 : ¬v44 := (c727.elim (fun hl => ((hl u_lm15_29)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm15_39)).elim))))
    have u_lm15_41 : ¬v17 := (lm13.elim id (fun r_0 => ((r_0 h_lm15_0)).elim))
    exact (lm14.elim (fun hl => ((u_lm15_41 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm15_18)).elim) (fun r_1 => (r_1 u_lm15_22)))))
  have lm16 : v17 ∨ ¬v16 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm16_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      intro h_lm16_1
      have u_lm16_0 : ¬v114 := (c1024.elim id (fun r_0 => ((h_lm16_0 r_0)).elim))
      have u_lm16_1 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 h_lm16_1)).elim))
      have u_lm16_2 : ¬v117 := (c1039.elim id (fun r_0 => ((h_lm16_0 r_0)).elim))
      have u_lm16_3 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 h_lm16_1)).elim))
      have u_lm16_4 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 h_lm16_1)).elim))
      have u_lm16_5 : ¬v121 := (c1058.elim id (fun r_0 => ((h_lm16_0 r_0)).elim))
      have u_lm16_6 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm16_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm16_4 hl)).elim) (fun r_2 => (u_lm16_5 r_2)))))).elim))
      have u_lm16_7 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_8 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_9 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_10 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_11 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_12 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_13 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_14 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_15 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm16_6)).elim))
      have u_lm16_16 : ¬v107 := (lm4.elim id (fun r_0 => ((h_lm16_0 r_0)).elim))
      have u_lm16_17 : ¬v108 := (lm5.elim id (fun r_0 => ((h_lm16_0 r_0)).elim))
      have u_lm16_18 : ¬v109 := lm7
      have u_lm16_19 : v110 := (c1009.elim (fun hl => ((h_lm16_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm16_18 hl)).elim) (fun r_1 => r_1))))
      have u_lm16_20 : v2 := (c1006.elim (fun hl => ((hl u_lm16_19)).elim) (fun r_0 => r_0))
      have u_lm16_21 : ¬v3 := (c17.elim (fun hl => ((hl u_lm16_20)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm16_1)).elim))))
      have u_lm16_22 : v4 := (c1.elim (fun hl => ((u_lm16_21 hl)).elim) (fun r_0 => r_0))
      have u_lm16_23 : ¬v106 := (c991.elim id (fun r_0 => ((u_lm16_21 r_0)).elim))
      have u_lm16_24 : v15 := (c993.elim id (fun r_0 => ((u_lm16_23 r_0)).elim))
      have u_lm16_25 : ¬v42 := (c121.elim (fun hl => ((hl u_lm16_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm16_1)).elim) (fun r_1 => r_1))))
      have u_lm16_26 : ¬v111 := (c1012.elim id (fun r_0 => ((r_0 u_lm16_20)).elim))
      have u_lm16_27 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm16_22)).elim))
      have u_lm16_28 : ¬v113 := (c1020.elim id (fun r_0 => ((u_lm16_21 r_0)).elim))
      have u_lm16_29 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm16_26 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm16_27 hl)).elim) (fun r_2 => (u_lm16_28 r_2)))))).elim))
      have u_lm16_30 : ¬v45 := (c129.elim (fun hl => ((hl h_lm16_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm16_29)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm16_0 r_2)).elim))))))
      have u_lm16_31 : ¬v115 := (c1030.elim id (fun r_0 => ((r_0 u_lm16_24)).elim))
      have u_lm16_32 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm16_0 hl)).elim) (fun r_1 => (u_lm16_31 r_1)))).elim))
      have u_lm16_33 : ¬v71 := (c715.elim (fun hl => ((hl u_lm16_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm16_6)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm16_25 r_2)).elim))))))
      have u_lm16_34 : v118 := (c1044.elim (fun hl => ((u_lm16_25 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm16_1 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm16_2 hl)).elim) (fun r_2 => r_2))))))
      have u_lm16_35 : ¬v136 := (c1162.elim id (fun r_0 => ((u_lm16_25 r_0)).elim))
      have u_lm16_36 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm16_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm16_8 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm16_9 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm16_10 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm16_11 hl)).elim) (fun r_5 => (u_lm16_35 r_5)))))))))))).elim))
      have u_lm16_37 : ¬v14 := (c303.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm16_24)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm16_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm16_29)).elim) (fun r_3 => (r_3.elim (fun hl => ((hl u_lm16_36)).elim) (fun r_4 => (h_lm16_0 r_4)))))))))).elim))
      have u_lm16_38 : v105 := (c989.elim (fun hl => ((u_lm16_37 hl)).elim) (fun r_0 => r_0))
      have u_lm16_39 : v1 := (c987.elim (fun hl => ((hl u_lm16_38)).elim) (fun r_0 => r_0))
      have u_lm16_40 : ¬v29 := (c43.elim (fun hl => ((hl u_lm16_39)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm16_20)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm16_22)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm16_21 r_3)).elim))))))))
      have u_lm16_41 : v30 := (c3.elim (fun hl => ((u_lm16_40 hl)).elim) (fun r_0 => r_0))
      have u_lm16_42 : ¬v122 := (c1067.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_43 : ¬v123 := (c1075.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_44 : ¬v124 := (c1081.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_45 : ¬v126 := (c1092.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_46 : ¬v127 := (c1102.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_47 : ¬v128 := (c1110.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_48 : ¬v129 := (c1116.elim id (fun r_0 => ((r_0 u_lm16_41)).elim))
      have u_lm16_49 : ¬v130 := (c1118.elim id (fun r_0 => ((u_lm16_40 r_0)).elim))
      have u_lm16_50 : v59 := (c1121.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm16_45 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm16_46 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm16_47 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm16_48 hl)).elim) (fun r_4 => (u_lm16_49 r_4)))))))))).elim))
      exact (lm14.elim (fun hl => ((h_lm16_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm16_50)).elim) (fun r_1 => (r_1 h_lm16_1)))))
  have lm17 : ¬v2 ∨ ¬v16 := by
    by_cases hpos_0 : ¬v2
    · exact Or.inl hpos_0
    · have h_lm17_0 : v2 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm17_1
      have u_lm17_0 : ¬v3 := (c17.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm17_1)).elim))))
      have u_lm17_1 : v4 := (c1.elim (fun hl => ((u_lm17_0 hl)).elim) (fun r_0 => r_0))
      have u_lm17_2 : ¬v17 := (c18.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm17_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm17_0 r_2)).elim))))))
      exact (lm16.elim (fun hl => ((u_lm17_2 hl)).elim) (fun r_0 => (r_0 h_lm17_1)))
  have lm18 : v3 ∨ ¬v16 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm18_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      intro h_lm18_1
      have u_lm18_0 : v4 := (c1.elim (fun hl => ((h_lm18_0 hl)).elim) (fun r_0 => r_0))
      have u_lm18_1 : ¬v106 := (c991.elim id (fun r_0 => ((h_lm18_0 r_0)).elim))
      have u_lm18_2 : v15 := (c993.elim id (fun r_0 => ((u_lm18_1 r_0)).elim))
      have u_lm18_3 : ¬v42 := (c121.elim (fun hl => ((hl u_lm18_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm18_1)).elim) (fun r_1 => r_1))))
      have u_lm18_4 : ¬v108 := (c999.elim id (fun r_0 => ((h_lm18_0 r_0)).elim))
      have u_lm18_5 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
      have u_lm18_6 : ¬v111 := (c1014.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
      have u_lm18_7 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm18_0)).elim))
      have u_lm18_8 : ¬v113 := (c1020.elim id (fun r_0 => ((h_lm18_0 r_0)).elim))
      have u_lm18_9 : v18 := (c1022.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_7 hl)).elim) (fun r_2 => (u_lm18_8 r_2)))))).elim))
      have u_lm18_10 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_11 : ¬v115 := (c1030.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_12 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_10 hl)).elim) (fun r_1 => (u_lm18_11 r_1)))).elim))
      have u_lm18_13 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_14 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_15 : v118 := (c1044.elim (fun hl => ((u_lm18_3 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm18_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_14 hl)).elim) (fun r_2 => r_2))))))
      have u_lm18_16 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_17 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm18_2)).elim))
      have u_lm18_18 : ¬v121 := (c1059.elim id (fun r_0 => ((r_0 h_lm18_1)).elim))
      have u_lm18_19 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_17 hl)).elim) (fun r_2 => (u_lm18_18 r_2)))))).elim))
      have u_lm18_20 : ¬v71 := (c715.elim (fun hl => ((hl u_lm18_12)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_19)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm18_3 r_2)).elim))))))
      have u_lm18_21 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_22 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_23 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_24 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_25 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm18_19)).elim))
      have u_lm18_26 : ¬v136 := (c1162.elim id (fun r_0 => ((u_lm18_3 r_0)).elim))
      have u_lm18_27 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_21 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_22 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm18_23 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm18_24 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm18_25 hl)).elim) (fun r_5 => (u_lm18_26 r_5)))))))))))).elim))
      have u_lm18_28 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_29 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm18_12)).elim))
      have u_lm18_30 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm18_19)).elim))
      have u_lm18_31 : ¬v140 := (c1189.elim id (fun r_0 => ((u_lm18_3 r_0)).elim))
      have u_lm18_32 : ¬v144 := lm15
      have u_lm18_33 : v17 := (lm16.elim id (fun r_0 => ((r_0 h_lm18_1)).elim))
      have u_lm18_34 : ¬v2 := (c18.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm18_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm18_33)).elim) (fun r_2 => (h_lm18_0 r_2)))))).elim))
      have u_lm18_35 : v1 := (c0.elim id (fun r_0 => ((u_lm18_34 r_0)).elim))
      exact (c8.elim (fun hl => ((hl u_lm18_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm18_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm18_34 hl)).elim) (fun r_3 => (h_lm18_0 r_3)))))))))
  have lm19 : ¬v16 := by
    intro h_lm19_0
    have u_lm19_0 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_1 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_2 : ¬v117 := (c1041.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_3 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_4 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_5 : ¬v121 := (c1059.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_6 : v43 := (c1060.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm19_3 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm19_4 hl)).elim) (fun r_2 => (u_lm19_5 r_2)))))).elim))
    have u_lm19_7 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_8 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_9 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_10 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_11 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_12 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_13 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_14 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_15 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 u_lm19_6)).elim))
    have u_lm19_16 : ¬v109 := lm7
    have u_lm19_17 : ¬v144 := lm15
    have u_lm19_18 : v17 := (lm16.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_19 : ¬v44 := (c128.elim (fun hl => ((hl h_lm19_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_18)).elim) (fun r_1 => r_1))))
    have u_lm19_20 : ¬v141 := (c1194.elim id (fun r_0 => ((u_lm19_19 r_0)).elim))
    have u_lm19_21 : v74 := (c1195.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm19_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm19_13 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm19_14 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm19_15 hl)).elim) (fun r_4 => (u_lm19_20 r_4)))))))))).elim))
    have u_lm19_22 : ¬v2 := (lm17.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_23 : v1 := (c0.elim id (fun r_0 => ((u_lm19_22 r_0)).elim))
    have u_lm19_24 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm19_22 r_0)).elim))
    have u_lm19_25 : v14 := (c989.elim id (fun r_0 => ((u_lm19_24 r_0)).elim))
    have u_lm19_26 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm19_22 r_0)).elim))
    have u_lm19_27 : ¬v110 := (c1006.elim id (fun r_0 => ((u_lm19_22 r_0)).elim))
    have u_lm19_28 : ¬v112 := (c1016.elim id (fun r_0 => ((u_lm19_22 r_0)).elim))
    have u_lm19_29 : v3 := (lm18.elim id (fun r_0 => ((r_0 h_lm19_0)).elim))
    have u_lm19_30 : ¬v15 := (c7.elim (fun hl => ((hl u_lm19_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_29)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm19_22 r_2)).elim))))))
    have u_lm19_31 : ¬v41 := (c113.elim (fun hl => ((hl u_lm19_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm19_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm19_30 r_2)).elim))))))
    have u_lm19_32 : ¬v57 := (c168.elim (fun hl => ((hl u_lm19_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm19_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_18)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm19_30 r_3)).elim))))))))
    have u_lm19_33 : v58 := (c5.elim (fun hl => ((u_lm19_32 hl)).elim) (fun r_0 => r_0))
    have u_lm19_34 : ¬v18 := (c334.elim (fun hl => ((hl u_lm19_25)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm19_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_18)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl u_lm19_21)).elim) (fun r_4 => (u_lm19_30 r_4)))).elim))))))))
    have u_lm19_35 : v106 := (c993.elim (fun hl => ((u_lm19_30 hl)).elim) (fun r_0 => r_0))
    have u_lm19_36 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm19_29)).elim))
    have u_lm19_37 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm19_29)).elim))
    have u_lm19_38 : v113 := (c1022.elim (fun hl => ((u_lm19_34 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm19_37 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm19_28 hl)).elim) (fun r_2 => r_2))))))
    have u_lm19_39 : v4 := (c1021.elim (fun hl => ((hl u_lm19_38)).elim) (fun r_0 => r_0))
    have u_lm19_40 : ¬v30 := (c51.elim (fun hl => ((hl u_lm19_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm19_29)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm19_39)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm19_22 r_3)).elim))))))))
    have u_lm19_41 : v29 := (c3.elim id (fun r_0 => ((u_lm19_40 r_0)).elim))
    exact (lm0.elim (fun hl => ((hl u_lm19_41)).elim) (fun r_0 => (u_lm19_32 r_0)))
  have lm22 : ¬v106 := by
    intro h_lm22_0
    have u_lm22_0 : v1 := (c990.elim (fun hl => ((hl h_lm22_0)).elim) (fun r_0 => r_0))
    have u_lm22_1 : v3 := (c991.elim (fun hl => ((hl h_lm22_0)).elim) (fun r_0 => r_0))
    have u_lm22_2 : ¬v2 := (c992.elim (fun hl => ((hl h_lm22_0)).elim) (fun r_0 => r_0))
    have u_lm22_3 : ¬v15 := (c7.elim (fun hl => ((hl u_lm22_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm22_2 r_2)).elim))))))
    have u_lm22_4 : v14 := (c2.elim id (fun r_0 => ((u_lm22_3 r_0)).elim))
    have u_lm22_5 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm22_2 r_0)).elim))
    have u_lm22_6 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm22_1)).elim))
    have u_lm22_7 : ¬v108 := (c998.elim id (fun r_0 => ((u_lm22_2 r_0)).elim))
    have u_lm22_8 : v16 := (c1000.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_6 hl)).elim) (fun r_1 => (u_lm22_7 r_1)))).elim))
    exact (lm19 u_lm22_8)
  have lm24 : v15 := by
    by_contra h_lm24_0
    have u_lm24_0 : v14 := (c2.elim id (fun r_0 => ((h_lm24_0 r_0)).elim))
    have u_lm24_1 : v106 := (c993.elim (fun hl => ((h_lm24_0 hl)).elim) (fun r_0 => r_0))
    exact (lm22 u_lm24_1)
  have lm28 : ¬v114 := by
    intro h_lm28_0
    have u_lm28_0 : v13 := (c1023.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => r_0))
    have u_lm28_1 : v17 := (c1024.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => r_0))
    have u_lm28_2 : ¬v14 := (c1025.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => r_0))
    have u_lm28_3 : v15 := (c2.elim (fun hl => ((u_lm28_2 hl)).elim) (fun r_0 => r_0))
    exact (c1026.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => (r_0 u_lm28_3)))
  have lm30 : ¬v43 := by
    intro h_lm30_0
    have u_lm30_0 : ¬v131 := (c1129.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_1 : ¬v132 := (c1140.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_2 : ¬v133 := (c1149.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_3 : ¬v134 := (c1156.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_4 : ¬v135 := (c1161.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_5 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_6 : ¬v138 := (c1179.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_7 : ¬v139 := (c1186.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_8 : ¬v140 := (c1191.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_9 : ¬v121 := (lm1.elim id (fun r_0 => ((r_0 h_lm30_0)).elim))
    have u_lm30_10 : ¬v109 := lm7
    have u_lm30_11 : ¬v144 := lm15
    have u_lm30_12 : ¬v16 := lm19
    have u_lm30_13 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm30_12 r_0)).elim))
    have u_lm30_14 : ¬v118 := (c1043.elim id (fun r_0 => ((u_lm30_12 r_0)).elim))
    have u_lm30_15 : ¬v106 := (lm3.elim id (fun r_0 => ((u_lm30_12 r_0)).elim))
    have u_lm30_16 : v15 := (c993.elim id (fun r_0 => ((u_lm30_15 r_0)).elim))
    have u_lm30_17 : ¬v17 := (c122.elim (fun hl => ((hl u_lm30_16)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl h_lm30_0)).elim) (fun r_2 => (u_lm30_12 r_2)))).elim))))
    exact (lm11.elim (fun hl => ((u_lm30_17 hl)).elim) (fun r_0 => (u_lm30_12 r_0)))
  have lm31 : v41 := by
    by_contra h_lm31_0
    have u_lm31_0 : ¬v135 := (c1158.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
    have u_lm31_1 : ¬v139 := (c1183.elim id (fun r_0 => ((h_lm31_0 r_0)).elim))
    have u_lm31_2 : ¬v109 := lm7
    have u_lm31_3 : ¬v144 := lm15
    have u_lm31_4 : ¬v16 := lm19
    have u_lm31_5 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm31_4 r_0)).elim))
    have u_lm31_6 : v114 := (c1031.elim (fun hl => ((h_lm31_0 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm31_5 r_1)).elim))))
    exact (lm28 u_lm31_6)
  have lm32 : v42 := by
    by_contra h_lm32_0
    have u_lm32_0 : ¬v136 := (c1162.elim id (fun r_0 => ((h_lm32_0 r_0)).elim))
    have u_lm32_1 : ¬v140 := (c1189.elim id (fun r_0 => ((h_lm32_0 r_0)).elim))
    have u_lm32_2 : ¬v109 := lm7
    have u_lm32_3 : ¬v144 := lm15
    have u_lm32_4 : ¬v16 := lm19
    have u_lm32_5 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm32_4 r_0)).elim))
    have u_lm32_6 : ¬v118 := (c1043.elim id (fun r_0 => ((u_lm32_4 r_0)).elim))
    have u_lm32_7 : ¬v106 := (lm3.elim id (fun r_0 => ((u_lm32_4 r_0)).elim))
    have u_lm32_8 : v15 := (c993.elim id (fun r_0 => ((u_lm32_7 r_0)).elim))
    have u_lm32_9 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm32_8)).elim))
    have u_lm32_10 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm32_9 hl)).elim) (fun r_1 => (u_lm32_5 r_1)))).elim))
    have u_lm32_11 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm32_8)).elim))
    have u_lm32_12 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm32_8)).elim))
    exact (c1044.elim (fun hl => ((h_lm32_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm32_11 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm32_12 hl)).elim) (fun r_2 => (u_lm32_6 r_2)))))))
  have lm35 : ¬v136 := by
    intro h_lm35_0
    have u_lm35_0 : v42 := (c1162.elim (fun hl => ((hl h_lm35_0)).elim) (fun r_0 => r_0))
    have u_lm35_1 : ¬v131 := (c1128.elim id (fun r_0 => ((r_0 u_lm35_0)).elim))
    have u_lm35_2 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm35_0)).elim))
    have u_lm35_3 : ¬v133 := (c1148.elim id (fun r_0 => ((r_0 u_lm35_0)).elim))
    have u_lm35_4 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm35_0)).elim))
    have u_lm35_5 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm35_0)).elim))
    have u_lm35_6 : v43 := (c1163.elim (fun hl => ((hl h_lm35_0)).elim) (fun r_0 => r_0))
    exact (lm30 u_lm35_6)
  have lm47 : ¬v140 := by
    intro h_lm47_0
    have u_lm47_0 : v42 := (c1189.elim (fun hl => ((hl h_lm47_0)).elim) (fun r_0 => r_0))
    have u_lm47_1 : ¬v131 := (c1128.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_2 : ¬v132 := (c1139.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_3 : ¬v133 := (c1148.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_4 : ¬v134 := (c1155.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_5 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_6 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_7 : ¬v138 := (c1178.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_8 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 u_lm47_0)).elim))
    have u_lm47_9 : v45 := (c1190.elim (fun hl => ((hl h_lm47_0)).elim) (fun r_0 => r_0))
    have u_lm47_10 : ¬v43 := (c1191.elim (fun hl => ((hl h_lm47_0)).elim) (fun r_0 => r_0))
    have u_lm47_11 : v44 := (c4.elim (fun hl => ((u_lm47_10 hl)).elim) (fun r_0 => r_0))
    exact (c1192.elim (fun hl => ((hl h_lm47_0)).elim) (fun r_0 => (r_0 u_lm47_11)))
  have lm51 : ¬v143 := by
    intro h_lm51_0
    have u_lm51_0 : v55 := (c1203.elim (fun hl => ((hl h_lm51_0)).elim) (fun r_0 => r_0))
    have u_lm51_1 : ¬v142 := (c1198.elim id (fun r_0 => ((r_0 u_lm51_0)).elim))
    have u_lm51_2 : v59 := (c1204.elim (fun hl => ((hl h_lm51_0)).elim) (fun r_0 => r_0))
    have u_lm51_3 : ¬v56 := (c1205.elim (fun hl => ((hl h_lm51_0)).elim) (fun r_0 => r_0))
    have u_lm51_4 : ¬v57 := (c1206.elim (fun hl => ((hl h_lm51_0)).elim) (fun r_0 => r_0))
    have u_lm51_5 : v58 := (c5.elim (fun hl => ((u_lm51_4 hl)).elim) (fun r_0 => r_0))
    exact (c1207.elim (fun hl => ((hl h_lm51_0)).elim) (fun r_0 => (r_0 u_lm51_5)))
  have lm52 : v142 := by
    by_contra h_lm52_0
    have u_lm52_0 : ¬v109 := lm7
    have u_lm52_1 : ¬v144 := lm15
    have u_lm52_2 : ¬v16 := lm19
    have u_lm52_3 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm52_2 r_0)).elim))
    have u_lm52_4 : ¬v118 := (c1043.elim id (fun r_0 => ((u_lm52_2 r_0)).elim))
    have u_lm52_5 : ¬v106 := (lm3.elim id (fun r_0 => ((u_lm52_2 r_0)).elim))
    have u_lm52_6 : v15 := (c993.elim id (fun r_0 => ((u_lm52_5 r_0)).elim))
    have u_lm52_7 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm52_6)).elim))
    have u_lm52_8 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm52_7 hl)).elim) (fun r_1 => (u_lm52_3 r_1)))).elim))
    have u_lm52_9 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm52_6)).elim))
    have u_lm52_10 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm52_6)).elim))
    have u_lm52_11 : v42 := (c1044.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm52_9 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm52_10 hl)).elim) (fun r_2 => (u_lm52_4 r_2)))))).elim))
    have u_lm52_12 : ¬v70 := (c714.elim (fun hl => ((hl u_lm52_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm52_11)).elim) (fun r_1 => r_1))))
    have u_lm52_13 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm52_6)).elim))
    have u_lm52_14 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm52_6)).elim))
    have u_lm52_15 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_16 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_17 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_18 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_19 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm52_11)).elim))
    have u_lm52_20 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_21 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm52_8)).elim))
    have u_lm52_22 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 u_lm52_11)).elim))
    have u_lm52_23 : ¬v141 := (lm6.elim (fun hl => ((hl u_lm52_11)).elim) (fun r_0 => r_0))
    have u_lm52_24 : v17 := (lm11.elim id (fun r_0 => ((u_lm52_2 r_0)).elim))
    have u_lm52_25 : ¬v43 := (c122.elim (fun hl => ((hl u_lm52_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm52_24)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm52_2 r_2)).elim))))))
    have u_lm52_26 : v44 := (c4.elim (fun hl => ((u_lm52_25 hl)).elim) (fun r_0 => r_0))
    have u_lm52_27 : ¬v73 := (c722.elim (fun hl => ((hl u_lm52_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm52_26)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm52_25 r_2)).elim))))))
    have u_lm52_28 : ¬v99 := (c900.elim (fun hl => ((hl u_lm52_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm52_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm52_26)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm52_25 r_3)).elim))))))))
    have u_lm52_29 : v121 := (c1060.elim (fun hl => ((u_lm52_25 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm52_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm52_14 hl)).elim) (fun r_2 => r_2))))))
    have u_lm52_30 : ¬v136 := (c1163.elim id (fun r_0 => ((u_lm52_25 r_0)).elim))
    have u_lm52_31 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm52_15 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm52_16 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm52_17 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm52_18 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm52_19 hl)).elim) (fun r_5 => (u_lm52_30 r_5)))))))))))).elim))
    have u_lm52_32 : ¬v140 := (c1192.elim id (fun r_0 => ((r_0 u_lm52_26)).elim))
    have u_lm52_33 : v74 := (c1195.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm52_20 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm52_21 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm52_22 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm52_32 hl)).elim) (fun r_4 => (u_lm52_23 r_4)))))))))).elim))
    have u_lm52_34 : v143 := (c1211.elim (fun hl => ((u_lm52_28 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((h_lm52_0 hl)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm52_1 r_2)).elim))))))
    exact (lm51 u_lm52_34)
  have lm54 : v60 := by
    by_contra h_lm54_0
    have u_lm54_0 : ¬v142 := (c1197.elim id (fun r_0 => ((h_lm54_0 r_0)).elim))
    exact (u_lm54_0 lm52)
  have lm57 : ¬v57 := by
    intro h_lm57_0
    have u_lm57_0 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 h_lm57_0)).elim))
    exact (u_lm57_0 lm52)
  have lm62 : False := by
    have u_lm62_0 : ¬v109 := lm7
    have u_lm62_1 : ¬v144 := lm15
    have u_lm62_2 : ¬v16 := lm19
    have u_lm62_3 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm62_2 r_0)).elim))
    have u_lm62_4 : ¬v118 := (c1043.elim id (fun r_0 => ((u_lm62_2 r_0)).elim))
    have u_lm62_5 : ¬v106 := (lm3.elim id (fun r_0 => ((u_lm62_2 r_0)).elim))
    have u_lm62_6 : v15 := (c993.elim id (fun r_0 => ((u_lm62_5 r_0)).elim))
    have u_lm62_7 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm62_6)).elim))
    have u_lm62_8 : v41 := (c1031.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm62_7 hl)).elim) (fun r_1 => (u_lm62_3 r_1)))).elim))
    have u_lm62_9 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 u_lm62_6)).elim))
    have u_lm62_10 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 u_lm62_6)).elim))
    have u_lm62_11 : v42 := (c1044.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm62_9 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm62_10 hl)).elim) (fun r_2 => (u_lm62_4 r_2)))))).elim))
    have u_lm62_12 : ¬v70 := (c714.elim (fun hl => ((hl u_lm62_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm62_11)).elim) (fun r_1 => r_1))))
    have u_lm62_13 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 u_lm62_6)).elim))
    have u_lm62_14 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 u_lm62_6)).elim))
    have u_lm62_15 : ¬v131 := (c1127.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_16 : ¬v132 := (c1138.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_17 : ¬v133 := (c1147.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_18 : ¬v134 := (c1154.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_19 : ¬v135 := (c1160.elim id (fun r_0 => ((r_0 u_lm62_11)).elim))
    have u_lm62_20 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_21 : ¬v138 := (c1177.elim id (fun r_0 => ((r_0 u_lm62_8)).elim))
    have u_lm62_22 : ¬v139 := (c1185.elim id (fun r_0 => ((r_0 u_lm62_11)).elim))
    have u_lm62_23 : ¬v141 := (lm6.elim (fun hl => ((hl u_lm62_11)).elim) (fun r_0 => r_0))
    have u_lm62_24 : v17 := (lm11.elim id (fun r_0 => ((u_lm62_2 r_0)).elim))
    have u_lm62_25 : ¬v43 := (c122.elim (fun hl => ((hl u_lm62_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm62_24)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm62_2 r_2)).elim))))))
    have u_lm62_26 : v44 := (c4.elim (fun hl => ((u_lm62_25 hl)).elim) (fun r_0 => r_0))
    have u_lm62_27 : ¬v73 := (c722.elim (fun hl => ((hl u_lm62_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm62_26)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm62_25 r_2)).elim))))))
    have u_lm62_28 : ¬v99 := (c900.elim (fun hl => ((hl u_lm62_8)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm62_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm62_26)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm62_25 r_3)).elim))))))))
    have u_lm62_29 : v121 := (c1060.elim (fun hl => ((u_lm62_25 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm62_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm62_14 hl)).elim) (fun r_2 => r_2))))))
    have u_lm62_30 : ¬v136 := (c1163.elim id (fun r_0 => ((u_lm62_25 r_0)).elim))
    have u_lm62_31 : v72 := (c1164.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm62_15 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm62_16 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm62_17 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm62_18 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm62_19 hl)).elim) (fun r_5 => (u_lm62_30 r_5)))))))))))).elim))
    have u_lm62_32 : ¬v140 := (c1192.elim id (fun r_0 => ((r_0 u_lm62_26)).elim))
    have u_lm62_33 : v74 := (c1195.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm62_20 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm62_21 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm62_22 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm62_32 hl)).elim) (fun r_4 => (u_lm62_23 r_4)))))))))).elim))
    have u_lm62_34 : ¬v143 := lm51
    have u_lm62_35 : v142 := (c1211.elim (fun hl => ((u_lm62_28 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((u_lm62_34 hl)).elim) (fun r_2 => (u_lm62_1 r_2)))).elim))))
    have u_lm62_36 : v54 := (c1196.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => r_0))
    have u_lm62_37 : v60 := (c1197.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => r_0))
    have u_lm62_38 : ¬v18 := (c177.elim (fun hl => ((hl u_lm62_6)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm62_24)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm62_37)).elim) (fun r_3 => (u_lm62_2 r_3)))).elim))))))
    have u_lm62_39 : ¬v55 := (c1198.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => r_0))
    have u_lm62_40 : ¬v56 := (c1199.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => r_0))
    have u_lm62_41 : ¬v57 := (c1200.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => r_0))
    have u_lm62_42 : v58 := (c5.elim (fun hl => ((u_lm62_41 hl)).elim) (fun r_0 => r_0))
    exact (c1201.elim (fun hl => ((hl u_lm62_35)).elim) (fun r_0 => (r_0 u_lm62_42)))
  exact lm62

private lemma c3_257_c6 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 1 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c7 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c8 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c17 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c18 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c42 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 0 ∈ Set.range a) ∨ ¬(1 * q + 1 ∈ Set.range a) ∨ ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(3 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_257_c43 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c51 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c112 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c113 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c114 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 2 * q + 2
      · subst hg15; exact hl_3 hxA
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c121 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c122 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c123 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact hl_3 hxA
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact hl_4 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c128 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c129 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c133 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c163 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c168 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c174 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_257_c175 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c177 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c303 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c334 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c441 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c714 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 9 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c715 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) ∨ (4 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg42 : x = 4 * q + 5
      · subst hg42; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c721 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(8 * q + 11 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c722 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(8 * q + 12 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg43 : x = 4 * q + 6
      · subst hg43; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c727 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_257_c899 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 15 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_257_c900 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 4 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(12 * q + 16 ∈ Set.range a) ∨ (4 * q + 6 ∈ Set.range a) := by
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

private lemma c3_257_c914 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(12 * q + 18 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_257_c978 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 7 ∈ Set.range a) ∨ ¬(6 * q + 9 ∈ Set.range a) ∨ ¬(12 * q + 16 ∈ Set.range a) ∨ (6 * q + 8 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg57 : x = 6 * q + 8
      · subst hg57; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_c984 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 9 ∈ Set.range a) ∨ ¬(6 * q + 10 ∈ Set.range a) ∨ ¬(12 * q + 19 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_257_f989 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_257_f993 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_257_f1000 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_257_f1009 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_257_f1022 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_257_f1031 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 4 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 4 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 4 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 4) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair114 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 4 := by omega
      exact ⟨hpair114 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega)⟩
    · right
      have hu_eq : u = 2 * q + 1 := by omega
      have hv_eq : v = 2 * q + 3 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega)⟩

private lemma c3_257_f1044 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 5 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 5 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 5 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 5) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair116 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 5 := by omega
      exact ⟨hpair116 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega)⟩
    · right
      by_cases hpair117 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 4 := by omega
        exact ⟨hpair117 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 2 * q + 2 := by omega
        have hv_eq : v = 2 * q + 3 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_257_f1060 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 6 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 6 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 6 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 6) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair119 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 6 := by omega
      exact ⟨hpair119 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
    · right
      by_cases hpair120 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 5 := by omega
        exact ⟨hpair120 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 2 * q + 2 := by omega
        have hv_eq : v = 2 * q + 4 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega)⟩

private lemma c3_257_f1085 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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
    by_cases hpair122 : u = 3 * q + 0
    · left
      have hv_eq : v = 3 * q + 8 := by omega
      exact ⟨hpair122 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 1) (by omega) (by omega), hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega)⟩
    · right
      by_cases hpair123 : u = 3 * q + 1
      · left
        have hv_eq : v = 3 * q + 7 := by omega
        exact ⟨hpair123 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega)⟩
      · right
        by_cases hpair124 : u = 3 * q + 2
        · left
          have hv_eq : v = 3 * q + 6 := by omega
          exact ⟨hpair124 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 3 * q + 3 := by omega
          have hv_eq : v = 3 * q + 5 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 4) (by omega) (by omega)⟩

private lemma c3_257_f1121 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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
    by_cases hpair126 : u = 3 * q + 0
    · left
      have hv_eq : v = 3 * q + 10 := by omega
      exact ⟨hpair126 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 1) (by omega) (by omega), hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega), hgap (3 * q + 9) (by omega) (by omega)⟩
    · right
      by_cases hpair127 : u = 3 * q + 1
      · left
        have hv_eq : v = 3 * q + 9 := by omega
        exact ⟨hpair127 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega)⟩
      · right
        by_cases hpair128 : u = 3 * q + 2
        · left
          have hv_eq : v = 3 * q + 8 := by omega
          exact ⟨hpair128 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega)⟩
        · right
          by_cases hpair129 : u = 3 * q + 3
          · left
            have hv_eq : v = 3 * q + 7 := by omega
            exact ⟨hpair129 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega)⟩
          · right
            have hu_eq : u = 3 * q + 4 := by omega
            have hv_eq : v = 3 * q + 6 := by omega
            exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 5) (by omega) (by omega)⟩

private lemma c3_257_f1164 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 8 * q + 11 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (4 * q + 6 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a)) (hrb : (4 * q + 6 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a)) :
    (8 * q + 11 ∈ Set.range a) ∨ ((4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)) ∨ ((4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)) ∨ ((4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)) ∨ ((4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)) ∨ ((4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)) ∨ ((4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)) := by
  by_cases htgt : (8 * q + 11 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 8 * q + 11) (lo := 4 * q + 0) (hi := 4 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨4 * q + 6, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨4 * q + 6, by omega, by omega, hrb⟩)
    by_cases hpair131 : u = 4 * q + 0
    · left
      have hv_eq : v = 4 * q + 11 := by omega
      exact ⟨hpair131 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 1) (by omega) (by omega), hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega), hgap (4 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair132 : u = 4 * q + 1
      · left
        have hv_eq : v = 4 * q + 10 := by omega
        exact ⟨hpair132 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair133 : u = 4 * q + 2
        · left
          have hv_eq : v = 4 * q + 9 := by omega
          exact ⟨hpair133 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega)⟩
        · right
          by_cases hpair134 : u = 4 * q + 3
          · left
            have hv_eq : v = 4 * q + 8 := by omega
            exact ⟨hpair134 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega)⟩
          · right
            by_cases hpair135 : u = 4 * q + 4
            · left
              have hv_eq : v = 4 * q + 7 := by omega
              exact ⟨hpair135 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega)⟩
            · right
              have hu_eq : u = 4 * q + 5 := by omega
              have hv_eq : v = 4 * q + 6 := by omega
              exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_257_f1195 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 8 * q + 13 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (4 * q + 6 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a)) (hrb : (4 * q + 6 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a)) :
    (8 * q + 13 ∈ Set.range a) ∨ ((4 * q + 2 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)) ∨ ((4 * q + 3 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)) ∨ ((4 * q + 4 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)) ∨ ((4 * q + 5 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)) ∨ ((4 * q + 6 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a)) := by
  by_cases htgt : (8 * q + 13 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 8 * q + 13) (lo := 4 * q + 0) (hi := 4 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨4 * q + 6, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨4 * q + 6, by omega, by omega, hrb⟩)
    by_cases hpair137 : u = 4 * q + 2
    · left
      have hv_eq : v = 4 * q + 11 := by omega
      exact ⟨hpair137 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega), hgap (4 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair138 : u = 4 * q + 3
      · left
        have hv_eq : v = 4 * q + 10 := by omega
        exact ⟨hpair138 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair139 : u = 4 * q + 4
        · left
          have hv_eq : v = 4 * q + 9 := by omega
          exact ⟨hpair139 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega)⟩
        · right
          by_cases hpair140 : u = 4 * q + 5
          · left
            have hv_eq : v = 4 * q + 8 := by omega
            exact ⟨hpair140 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega)⟩
          · right
            have hu_eq : u = 4 * q + 6 := by omega
            have hv_eq : v = 4 * q + 7 := by omega
            exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_257_f1211 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 12 * q + 16 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (6 * q + 8 ∈ Set.range a) ∨ (6 * q + 9 ∈ Set.range a)) (hrb : (6 * q + 8 ∈ Set.range a) ∨ (6 * q + 9 ∈ Set.range a)) :
    (12 * q + 16 ∈ Set.range a) ∨ ((6 * q + 5 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)) ∨ ((6 * q + 6 ∈ Set.range a) ∧ (6 * q + 10 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a)) ∨ ((6 * q + 7 ∈ Set.range a) ∧ (6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a)) := by
  by_cases htgt : (12 * q + 16 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 12 * q + 16) (lo := 6 * q + 0) (hi := 6 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨6 * q + 8, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨6 * q + 8, by omega, by omega, hrb⟩)
    by_cases hpair142 : u = 6 * q + 5
    · left
      have hv_eq : v = 6 * q + 11 := by omega
      exact ⟨hpair142 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega), hgap (6 * q + 8) (by omega) (by omega), hgap (6 * q + 9) (by omega) (by omega), hgap (6 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair143 : u = 6 * q + 6
      · left
        have hv_eq : v = 6 * q + 10 := by omega
        exact ⟨hpair143 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 7) (by omega) (by omega), hgap (6 * q + 8) (by omega) (by omega), hgap (6 * q + 9) (by omega) (by omega)⟩
      · right
        have hu_eq : u = 6 * q + 7 := by omega
        have hv_eq : v = 6 * q + 9 := by omega
        exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 8) (by omega) (by omega)⟩

/-- **Core Hit Theorem (`c3_257`):** For every strictly increasing positive
    SOCF sequence `a` and every `q ≥ 1`, some `(m, i) ∈ cPairs_c3_257` has `m*q + i ∈ D2 a`. -/
theorem l6_hit_d2_c3_257 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ p ∈ cPairs_c3_257, p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a := by
  by_contra hno
  push_neg at hno
  have hnd : ∀ m i : ℕ, (m, i) ∈ cPairs_c3_257 → m * q + i ∉ Erdos839LogUB64_99.D2 a :=
    fun m i hm => hno (m, i) hm
  have c0 : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 0) (by omega)
      (hnd 1 0 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 1 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c1 : (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 2) (by omega)
      (hnd 1 2 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 3 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c2 : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 2 * q + 1) (by omega)
      (hnd 2 1 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 2 2 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c3 : (3 * q + 4 ∈ Set.range a) ∨ (3 * q + 5 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 3 * q + 4) (by omega)
      (hnd 3 4 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 3 5 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c4 : (4 * q + 6 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 4 * q + 6) (by omega)
      (hnd 4 6 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 4 7 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c5 : (6 * q + 8 ∈ Set.range a) ∨ (6 * q + 9 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 6 * q + 8) (by omega)
      (hnd 6 8 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 6 9 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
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
  let w114 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w115 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a)
  let w116 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w117 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w118 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a)
  let w119 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w120 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w121 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w122 : Prop := (3 * q + 0 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)
  let w123 : Prop := (3 * q + 1 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)
  let w124 : Prop := (3 * q + 2 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)
  let w125 : Prop := (3 * q + 3 ∈ Set.range a) ∧ (3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a)
  let w126 : Prop := (3 * q + 0 ∈ Set.range a) ∧ (3 * q + 10 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 9 ∈ Set.range a)
  let w127 : Prop := (3 * q + 1 ∈ Set.range a) ∧ (3 * q + 9 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a)
  let w128 : Prop := (3 * q + 2 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)
  let w129 : Prop := (3 * q + 3 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)
  let w130 : Prop := (3 * q + 4 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)
  let w131 : Prop := (4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)
  let w132 : Prop := (4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)
  let w133 : Prop := (4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)
  let w134 : Prop := (4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)
  let w135 : Prop := (4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)
  let w136 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)
  let w137 : Prop := (4 * q + 2 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)
  let w138 : Prop := (4 * q + 3 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)
  let w139 : Prop := (4 * q + 4 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)
  let w140 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)
  let w141 : Prop := (4 * q + 6 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a)
  let w142 : Prop := (6 * q + 5 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)
  let w143 : Prop := (6 * q + 6 ∈ Set.range a) ∧ (6 * q + 10 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a)
  let w144 : Prop := (6 * q + 7 ∈ Set.range a) ∧ (6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a)
  have c6 := c3_257_c6 a hpos hmono hsocf q
  have c7 := c3_257_c7 a hpos hmono hsocf q
  have c8 := c3_257_c8 a hpos hmono hsocf q
  have c17 := c3_257_c17 a hpos hmono hsocf q
  have c18 := c3_257_c18 a hpos hmono hsocf q
  have c42 := c3_257_c42 a hpos hmono hsocf q
  have c43 := c3_257_c43 a hpos hmono hsocf q
  have c51 := c3_257_c51 a hpos hmono hsocf q
  have c112 := c3_257_c112 a hpos hmono hsocf q
  have c113 := c3_257_c113 a hpos hmono hsocf q
  have c114 := c3_257_c114 a hpos hmono hsocf q
  have c121 := c3_257_c121 a hpos hmono hsocf q
  have c122 := c3_257_c122 a hpos hmono hsocf q
  have c123 := c3_257_c123 a hpos hmono hsocf q
  have c128 := c3_257_c128 a hpos hmono hsocf q
  have c129 := c3_257_c129 a hpos hmono hsocf q
  have c133 := c3_257_c133 a hpos hmono hsocf q
  have c163 := c3_257_c163 a hpos hmono hsocf q
  have c168 := c3_257_c168 a hpos hmono hsocf q
  have c174 := c3_257_c174 a hpos hmono hsocf q
  have c175 := c3_257_c175 a hpos hmono hsocf q
  have c177 := c3_257_c177 a hpos hmono hsocf q
  have c303 := c3_257_c303 a hpos hmono hsocf q
  have c334 := c3_257_c334 a hpos hmono hsocf q
  have c441 := c3_257_c441 a hpos hmono hsocf q
  have c714 := c3_257_c714 a hpos hmono hsocf q
  have c715 := c3_257_c715 a hpos hmono hsocf q
  have c721 := c3_257_c721 a hpos hmono hsocf q
  have c722 := c3_257_c722 a hpos hmono hsocf q
  have c727 := c3_257_c727 a hpos hmono hsocf q
  have c899 := c3_257_c899 a hpos hmono hsocf q
  have c900 := c3_257_c900 a hpos hmono hsocf q
  have c914 := c3_257_c914 a hpos hmono hsocf q
  have c978 := c3_257_c978 a hpos hmono hsocf q
  have c984 := c3_257_c984 a hpos hmono hsocf q
  have c987 : ¬w105 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c988 : ¬w105 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c989 : (2 * q + 1 ∈ Set.range a) ∨ w105 := c3_257_f989 a hmono q hq (hnd 2 1 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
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
  have c993 : (2 * q + 2 ∈ Set.range a) ∨ w106 := c3_257_f993 a hmono q hq (hnd 2 2 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c994 : ¬w107 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c995 : ¬w107 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.1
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
  have c1000 : (2 * q + 3 ∈ Set.range a) ∨ w107 ∨ w108 := c3_257_f1000 a hmono q hq (hnd 2 3 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1001 : ¬w109 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1002 : ¬w109 ∨ (1 * q + 4 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.1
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
  have c1008 : ¬w110 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1009 : (2 * q + 4 ∈ Set.range a) ∨ w109 ∨ w110 := c3_257_f1009 a hmono q hq (hnd 2 4 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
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
  have c1022 : (2 * q + 5 ∈ Set.range a) ∨ w111 ∨ w112 ∨ w113 := c3_257_f1022 a hmono q hq (hnd 2 5 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1023 : ¬w114 ∨ (2 * q + 0 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1024 : ¬w114 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1025 : ¬w114 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1026 : ¬w114 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1027 : ¬w114 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1029 : ¬w115 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1030 : ¬w115 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1031 : (4 * q + 4 ∈ Set.range a) ∨ w114 ∨ w115 := c3_257_f1031 a hmono q hq (hnd 4 4 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1033 : ¬w116 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1035 : ¬w116 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1036 : ¬w116 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1037 : ¬w116 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c1039 : ¬w117 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1040 : ¬w117 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1041 : ¬w117 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1042 : ¬w118 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1043 : ¬w118 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1044 : (4 * q + 5 ∈ Set.range a) ∨ w116 ∨ w117 ∨ w118 := c3_257_f1044 a hmono q hq (hnd 4 5 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1048 : ¬w119 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1049 : ¬w119 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1050 : ¬w119 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1053 : ¬w120 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1054 : ¬w120 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1055 : ¬w120 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1056 : ¬w120 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1057 : ¬w121 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1058 : ¬w121 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1059 : ¬w121 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1060 : (4 * q + 6 ∈ Set.range a) ∨ w119 ∨ w120 ∨ w121 := c3_257_f1060 a hmono q hq (hnd 4 6 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1066 : ¬w122 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1067 : ¬w122 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1074 : ¬w123 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1075 : ¬w123 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1080 : ¬w124 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1081 : ¬w124 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1082 : ¬w125 ∨ (3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1083 : ¬w125 ∨ (3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1085 : (6 * q + 8 ∈ Set.range a) ∨ w122 ∨ w123 ∨ w124 ∨ w125 := c3_257_f1085 a hmono q hq (hnd 6 8 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c3 c3
  have c1090 : ¬w126 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1092 : ¬w126 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1100 : ¬w127 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1102 : ¬w127 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1108 : ¬w128 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1110 : ¬w128 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1116 : ¬w129 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1118 : ¬w130 ∨ (3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1121 : (6 * q + 10 ∈ Set.range a) ∨ w126 ∨ w127 ∨ w128 ∨ w129 ∨ w130 := c3_257_f1121 a hmono q hq (hnd 6 10 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c3 c3
  have c1127 : ¬w131 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1128 : ¬w131 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1129 : ¬w131 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1138 : ¬w132 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1139 : ¬w132 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1140 : ¬w132 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1145 : ¬w133 ∨ (4 * q + 9 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1147 : ¬w133 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1148 : ¬w133 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1149 : ¬w133 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1154 : ¬w134 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1155 : ¬w134 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1156 : ¬w134 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1158 : ¬w135 ∨ (4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1160 : ¬w135 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1161 : ¬w135 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1162 : ¬w136 ∨ (4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1163 : ¬w136 ∨ (4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1164 : (8 * q + 11 ∈ Set.range a) ∨ w131 ∨ w132 ∨ w133 ∨ w134 ∨ w135 ∨ w136 := c3_257_f1164 a hmono q hq (hnd 8 11 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c4 c4
  have c1168 : ¬w137 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1169 : ¬w137 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1170 : ¬w137 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1177 : ¬w138 ∨ ¬(4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1178 : ¬w138 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1179 : ¬w138 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1183 : ¬w139 ∨ (4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1185 : ¬w139 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1186 : ¬w139 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1189 : ¬w140 ∨ (4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1190 : ¬w140 ∨ (4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1191 : ¬w140 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1192 : ¬w140 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1193 : ¬w141 ∨ (4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1194 : ¬w141 ∨ (4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1195 : (8 * q + 13 ∈ Set.range a) ∨ w137 ∨ w138 ∨ w139 ∨ w140 ∨ w141 := c3_257_f1195 a hmono q hq (hnd 8 13 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c4 c4
  have c1196 : ¬w142 ∨ (6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1197 : ¬w142 ∨ (6 * q + 11 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1198 : ¬w142 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1199 : ¬w142 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1200 : ¬w142 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1201 : ¬w142 ∨ ¬(6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1202 : ¬w142 ∨ ¬(6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.2.2
    · exact Or.inl hw
  have c1203 : ¬w143 ∨ (6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1204 : ¬w143 ∨ (6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1205 : ¬w143 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1206 : ¬w143 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1207 : ¬w143 ∨ ¬(6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1208 : ¬w144 ∨ (6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1209 : ¬w144 ∨ (6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1210 : ¬w144 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1211 : (12 * q + 16 ∈ Set.range a) ∨ w142 ∨ w143 ∨ w144 := c3_257_f1211 a hmono q hq (hnd 12 16 (by simp only [cPairs_c3_257, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c5 c5
  exact unsat_core_c3_257
    (1 * q + 0 ∈ Set.range a) (1 * q + 1 ∈ Set.range a) (1 * q + 2 ∈ Set.range a) (1 * q + 3 ∈ Set.range a)
    (1 * q + 4 ∈ Set.range a) (2 * q + 0 ∈ Set.range a) (2 * q + 1 ∈ Set.range a) (2 * q + 2 ∈ Set.range a)
    (2 * q + 3 ∈ Set.range a) (2 * q + 4 ∈ Set.range a) (2 * q + 5 ∈ Set.range a) (3 * q + 3 ∈ Set.range a)
    (3 * q + 4 ∈ Set.range a) (3 * q + 5 ∈ Set.range a) (4 * q + 3 ∈ Set.range a) (4 * q + 4 ∈ Set.range a)
    (4 * q + 5 ∈ Set.range a) (4 * q + 6 ∈ Set.range a) (4 * q + 7 ∈ Set.range a) (4 * q + 8 ∈ Set.range a)
    (4 * q + 9 ∈ Set.range a) (6 * q + 5 ∈ Set.range a) (6 * q + 6 ∈ Set.range a) (6 * q + 7 ∈ Set.range a)
    (6 * q + 8 ∈ Set.range a) (6 * q + 9 ∈ Set.range a) (6 * q + 10 ∈ Set.range a) (6 * q + 11 ∈ Set.range a)
    (8 * q + 9 ∈ Set.range a) (8 * q + 10 ∈ Set.range a) (8 * q + 11 ∈ Set.range a) (8 * q + 12 ∈ Set.range a)
    (8 * q + 13 ∈ Set.range a) (12 * q + 15 ∈ Set.range a) (12 * q + 16 ∈ Set.range a) (12 * q + 18 ∈ Set.range a)
    (12 * q + 19 ∈ Set.range a) w105 w106 w107
    w108 w109 w110 w111
    w112 w113 w114 w115
    w116 w117 w118 w119
    w120 w121 w122 w123
    w124 w125 w126 w127
    w128 w129 w130 w131
    w132 w133 w134 w135
    w136 w137 w138 w139
    w140 w141 w142 w143
    w144
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c17 c18 c42 c43 c51 c112 c113
    c114 c121 c122 c123 c128 c129 c133 c163 c168 c174 c175 c177 c303 c334 c441 c714
    c715 c721 c722 c727 c899 c900 c914 c978 c984 c987 c988 c989 c990 c991 c992 c993
    c994 c995 c996 c997 c998 c999 c1000 c1001 c1002 c1003 c1004 c1005 c1006 c1008 c1009 c1012
    c1013 c1014 c1016 c1019 c1020 c1021 c1022 c1023 c1024 c1025 c1026 c1027 c1029 c1030 c1031 c1033
    c1035 c1036 c1037 c1039 c1040 c1041 c1042 c1043 c1044 c1048 c1049 c1050 c1053 c1054 c1055 c1056
    c1057 c1058 c1059 c1060 c1066 c1067 c1074 c1075 c1080 c1081 c1082 c1083 c1085 c1090 c1092 c1100
    c1102 c1108 c1110 c1116 c1118 c1121 c1127 c1128 c1129 c1138 c1139 c1140 c1145 c1147 c1148 c1149
    c1154 c1155 c1156 c1158 c1160 c1161 c1162 c1163 c1164 c1168 c1169 c1170 c1177 c1178 c1179 c1183
    c1185 c1186 c1189 c1190 c1191 c1192 c1193 c1194 c1195 c1196 c1197 c1198 c1199 c1200 c1201 c1202
    c1203 c1204 c1205 c1206 c1207 c1208 c1209 c1210 c1211


lemma c3_257_p2_sum : ∑ p ∈ cPairs_c3_257, p.2 = 119 := by decide
lemma c3_257_bounds : ∀ p ∈ cPairs_c3_257, 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 20 := by decide
lemma c3_257_dvd24 : ∀ p ∈ cPairs_c3_257, p.1 ∣ 24 := by decide

end LogUB179C3_257
