import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.Erdos839LogUB64_99

/-!
# Campaign VI `L6` Core `c3_70` (Component of `δ̄_log(A) ≤ 179 / 279`)

Pure-`Prop` used-clause DRAT→Lean proof term — ZERO `decide` on SAT core, ZERO `native_decide`,
ZERO `set_option`, ZERO `sorry`, ZERO custom axioms.
-/

open Finset

namespace LogUB179C3_70

/-- Pairs `(m, i)` in core `c3_70`. -/
def cPairs_c3_70 : Finset (ℕ × ℕ) := {(1,0), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (3,5), (3,6), (4,3), (4,5), (4,6), (4,7), (4,8), (6,6), (6,7), (6,9), (6,10), (8,11), (12,14), (12,20)}

private theorem unsat_core_c3_70 (v1 v2 v3 v4 v14 v15 v16 v17 v18 v19 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v40 v41 v42 v43 v44 v45 v46 v53 v54 v55 v56 v57 v58 v59 v60 v69 v71 v72 v73 v74 v75 v76 v97 v100 v102 v103 v104 v105 v106 v107 v108 v109 v110 v111 v112 v113 v114 v115 v116 v117 v118 v119 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v131 v132 v133 v134 v135 v136 v137 v138 v139 v140 v141 v142 v143 v144 v145 : Prop)
    (c0 : v1 ∨ v2)
    (c1 : v3 ∨ v4)
    (c2 : v14 ∨ v15)
    (c3 : v30 ∨ v31)
    (c4 : v44 ∨ v45)
    (c5 : v55 ∨ v56)
    (c6 : v58 ∨ v59)
    (c7 : ¬v1 ∨ ¬v2 ∨ ¬v14)
    (c8 : ¬v1 ∨ ¬v3 ∨ ¬v15 ∨ v2)
    (c9 : ¬v1 ∨ ¬v4 ∨ ¬v16 ∨ v2 ∨ v3)
    (c18 : ¬v2 ∨ ¬v3 ∨ ¬v16)
    (c19 : ¬v2 ∨ ¬v4 ∨ ¬v17 ∨ v3)
    (c27 : ¬v3 ∨ ¬v4 ∨ ¬v18)
    (c43 : ¬v1 ∨ ¬v2 ∨ ¬v3 ∨ ¬v28)
    (c44 : ¬v1 ∨ ¬v2 ∨ ¬v4 ∨ ¬v29 ∨ v3)
    (c68 : ¬v2 ∨ ¬v3 ∨ ¬v4 ∨ ¬v31)
    (c113 : ¬v14 ∨ ¬v15 ∨ ¬v40)
    (c114 : ¬v14 ∨ ¬v16 ∨ ¬v41 ∨ v15)
    (c115 : ¬v14 ∨ ¬v17 ∨ ¬v42 ∨ v15 ∨ v16)
    (c116 : ¬v14 ∨ ¬v18 ∨ ¬v43 ∨ v15 ∨ v16 ∨ v17)
    (c122 : ¬v15 ∨ ¬v16 ∨ ¬v42)
    (c123 : ¬v15 ∨ ¬v17 ∨ ¬v43 ∨ v16)
    (c124 : ¬v15 ∨ ¬v18 ∨ ¬v44 ∨ v16 ∨ v17)
    (c129 : ¬v16 ∨ ¬v17 ∨ ¬v44)
    (c130 : ¬v16 ∨ ¬v18 ∨ ¬v45 ∨ v17)
    (c134 : ¬v17 ∨ ¬v18 ∨ ¬v46)
    (c163 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v55)
    (c164 : ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v56 ∨ v16)
    (c165 : ¬v14 ∨ ¬v15 ∨ ¬v18 ∨ ¬v57 ∨ v16 ∨ v17)
    (c169 : ¬v14 ∨ ¬v16 ∨ ¬v17 ∨ ¬v57 ∨ v15)
    (c175 : ¬v15 ∨ ¬v16 ∨ ¬v17 ∨ ¬v58)
    (c176 : ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v59 ∨ v17)
    (c178 : ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v60 ∨ v16)
    (c303 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v17 ∨ ¬v71)
    (c304 : ¬v14 ∨ ¬v15 ∨ ¬v16 ∨ ¬v18 ∨ ¬v72 ∨ v17)
    (c311 : ¬v14 ∨ ¬v15 ∨ ¬v17 ∨ ¬v18 ∨ ¬v73 ∨ v16)
    (c437 : ¬v28 ∨ ¬v29 ∨ ¬v56)
    (c442 : ¬v29 ∨ ¬v30 ∨ ¬v58)
    (c708 : ¬v40 ∨ ¬v42 ∨ ¬v69 ∨ v41)
    (c722 : ¬v42 ∨ ¬v43 ∨ ¬v72)
    (c723 : ¬v42 ∨ ¬v44 ∨ ¬v73 ∨ v43)
    (c728 : ¬v43 ∨ ¬v44 ∨ ¬v74)
    (c729 : ¬v43 ∨ ¬v45 ∨ ¬v75 ∨ v44)
    (c733 : ¬v44 ∨ ¬v45 ∨ ¬v76)
    (c883 : ¬v40 ∨ ¬v42 ∨ ¬v43 ∨ ¬v97 ∨ v41)
    (c916 : ¬v42 ∨ ¬v43 ∨ ¬v45 ∨ ¬v102 ∨ v44)
    (c919 : ¬v42 ∨ ¬v44 ∨ ¬v45 ∨ ¬v103 ∨ v43)
    (c921 : ¬v43 ∨ ¬v44 ∨ ¬v45 ∨ ¬v104)
    (c974 : ¬v55 ∨ ¬v57 ∨ ¬v97 ∨ v56)
    (c982 : ¬v57 ∨ ¬v58 ∨ ¬v100)
    (c986 : ¬v58 ∨ ¬v60 ∨ ¬v103 ∨ v59)
    (c988 : ¬v105 ∨ v1)
    (c989 : ¬v105 ∨ v2)
    (c990 : v14 ∨ v105)
    (c991 : ¬v106 ∨ v1)
    (c992 : ¬v106 ∨ v3)
    (c993 : ¬v106 ∨ ¬v2)
    (c994 : v15 ∨ v106)
    (c995 : ¬v107 ∨ v1)
    (c996 : ¬v107 ∨ v4)
    (c997 : ¬v107 ∨ ¬v2)
    (c998 : ¬v107 ∨ ¬v3)
    (c999 : ¬v108 ∨ v2)
    (c1000 : ¬v108 ∨ v3)
    (c1001 : v16 ∨ v107 ∨ v108)
    (c1004 : ¬v109 ∨ ¬v2)
    (c1005 : ¬v109 ∨ ¬v3)
    (c1006 : ¬v109 ∨ ¬v4)
    (c1007 : ¬v110 ∨ v2)
    (c1008 : ¬v110 ∨ v4)
    (c1009 : ¬v110 ∨ ¬v3)
    (c1010 : v17 ∨ v109 ∨ v110)
    (c1013 : ¬v111 ∨ ¬v2)
    (c1014 : ¬v111 ∨ ¬v3)
    (c1015 : ¬v111 ∨ ¬v4)
    (c1017 : ¬v112 ∨ v2)
    (c1019 : ¬v112 ∨ ¬v3)
    (c1020 : ¬v112 ∨ ¬v4)
    (c1021 : ¬v113 ∨ v3)
    (c1022 : ¬v113 ∨ v4)
    (c1023 : v18 ∨ v111 ∨ v112 ∨ v113)
    (c1025 : ¬v114 ∨ v16)
    (c1026 : ¬v114 ∨ ¬v14)
    (c1027 : ¬v114 ∨ ¬v15)
    (c1028 : ¬v115 ∨ v14)
    (c1029 : ¬v115 ∨ v15)
    (c1030 : v40 ∨ v114 ∨ v115)
    (c1032 : ¬v116 ∨ v18)
    (c1033 : ¬v116 ∨ ¬v14)
    (c1034 : ¬v116 ∨ ¬v15)
    (c1035 : ¬v116 ∨ ¬v16)
    (c1036 : ¬v116 ∨ ¬v17)
    (c1037 : ¬v117 ∨ v14)
    (c1038 : ¬v117 ∨ v17)
    (c1039 : ¬v117 ∨ ¬v15)
    (c1040 : ¬v117 ∨ ¬v16)
    (c1041 : ¬v118 ∨ v15)
    (c1042 : ¬v118 ∨ v16)
    (c1043 : v42 ∨ v116 ∨ v117 ∨ v118)
    (c1046 : ¬v119 ∨ ¬v14)
    (c1047 : ¬v119 ∨ ¬v15)
    (c1048 : ¬v119 ∨ ¬v16)
    (c1049 : ¬v119 ∨ ¬v17)
    (c1050 : ¬v119 ∨ ¬v18)
    (c1051 : ¬v120 ∨ v14)
    (c1052 : ¬v120 ∨ v18)
    (c1053 : ¬v120 ∨ ¬v15)
    (c1054 : ¬v120 ∨ ¬v16)
    (c1055 : ¬v120 ∨ ¬v17)
    (c1056 : ¬v121 ∨ v15)
    (c1057 : ¬v121 ∨ v17)
    (c1058 : ¬v121 ∨ ¬v16)
    (c1059 : v43 ∨ v119 ∨ v120 ∨ v121)
    (c1062 : ¬v122 ∨ ¬v14)
    (c1063 : ¬v122 ∨ ¬v15)
    (c1064 : ¬v122 ∨ ¬v16)
    (c1065 : ¬v122 ∨ ¬v17)
    (c1066 : ¬v122 ∨ ¬v18)
    (c1068 : ¬v123 ∨ v14)
    (c1070 : ¬v123 ∨ ¬v15)
    (c1071 : ¬v123 ∨ ¬v16)
    (c1072 : ¬v123 ∨ ¬v17)
    (c1073 : ¬v123 ∨ ¬v18)
    (c1074 : ¬v124 ∨ v15)
    (c1075 : ¬v124 ∨ v18)
    (c1076 : ¬v124 ∨ ¬v16)
    (c1077 : ¬v124 ∨ ¬v17)
    (c1078 : ¬v125 ∨ v16)
    (c1079 : ¬v125 ∨ v17)
    (c1080 : v44 ∨ v122 ∨ v123 ∨ v124 ∨ v125)
    (c1083 : ¬v126 ∨ ¬v14)
    (c1084 : ¬v126 ∨ ¬v15)
    (c1085 : ¬v126 ∨ ¬v16)
    (c1086 : ¬v126 ∨ ¬v17)
    (c1087 : ¬v126 ∨ ¬v18)
    (c1090 : ¬v127 ∨ v14)
    (c1092 : ¬v127 ∨ ¬v15)
    (c1093 : ¬v127 ∨ ¬v16)
    (c1094 : ¬v127 ∨ ¬v17)
    (c1095 : ¬v127 ∨ ¬v18)
    (c1097 : ¬v128 ∨ v15)
    (c1098 : ¬v128 ∨ v19)
    (c1099 : ¬v128 ∨ ¬v16)
    (c1100 : ¬v128 ∨ ¬v17)
    (c1101 : ¬v128 ∨ ¬v18)
    (c1102 : ¬v129 ∨ v16)
    (c1103 : ¬v129 ∨ v18)
    (c1104 : ¬v129 ∨ ¬v17)
    (c1105 : v45 ∨ v126 ∨ v127 ∨ v128 ∨ v129)
    (c1106 : ¬v130 ∨ v25)
    (c1107 : ¬v130 ∨ v35)
    (c1108 : ¬v130 ∨ ¬v26)
    (c1109 : ¬v130 ∨ ¬v27)
    (c1110 : ¬v130 ∨ ¬v28)
    (c1111 : ¬v130 ∨ ¬v29)
    (c1112 : ¬v130 ∨ ¬v30)
    (c1113 : ¬v130 ∨ ¬v31)
    (c1117 : ¬v131 ∨ v26)
    (c1118 : ¬v131 ∨ v34)
    (c1119 : ¬v131 ∨ ¬v27)
    (c1120 : ¬v131 ∨ ¬v28)
    (c1121 : ¬v131 ∨ ¬v29)
    (c1122 : ¬v131 ∨ ¬v30)
    (c1123 : ¬v131 ∨ ¬v31)
    (c1126 : ¬v132 ∨ v27)
    (c1127 : ¬v132 ∨ v33)
    (c1128 : ¬v132 ∨ ¬v28)
    (c1129 : ¬v132 ∨ ¬v29)
    (c1130 : ¬v132 ∨ ¬v30)
    (c1131 : ¬v132 ∨ ¬v31)
    (c1133 : ¬v133 ∨ v28)
    (c1134 : ¬v133 ∨ v32)
    (c1135 : ¬v133 ∨ ¬v29)
    (c1136 : ¬v133 ∨ ¬v30)
    (c1137 : ¬v133 ∨ ¬v31)
    (c1138 : ¬v134 ∨ v29)
    (c1141 : v59 ∨ v130 ∨ v131 ∨ v132 ∨ v133 ∨ v134)
    (c1146 : ¬v135 ∨ ¬v40)
    (c1148 : ¬v135 ∨ ¬v42)
    (c1149 : ¬v135 ∨ ¬v43)
    (c1150 : ¬v135 ∨ ¬v44)
    (c1151 : ¬v135 ∨ ¬v45)
    (c1157 : ¬v136 ∨ ¬v40)
    (c1159 : ¬v136 ∨ ¬v42)
    (c1160 : ¬v136 ∨ ¬v43)
    (c1161 : ¬v136 ∨ ¬v44)
    (c1162 : ¬v136 ∨ ¬v45)
    (c1166 : ¬v137 ∨ ¬v40)
    (c1168 : ¬v137 ∨ ¬v42)
    (c1169 : ¬v137 ∨ ¬v43)
    (c1170 : ¬v137 ∨ ¬v44)
    (c1171 : ¬v137 ∨ ¬v45)
    (c1172 : ¬v138 ∨ v40)
    (c1173 : ¬v138 ∨ v45)
    (c1175 : ¬v138 ∨ ¬v42)
    (c1176 : ¬v138 ∨ ¬v43)
    (c1178 : ¬v139 ∨ v41)
    (c1180 : ¬v139 ∨ ¬v42)
    (c1181 : ¬v139 ∨ ¬v43)
    (c1182 : ¬v140 ∨ v42)
    (c1183 : ¬v140 ∨ v43)
    (c1184 : v72 ∨ v135 ∨ v136 ∨ v137 ∨ v138 ∨ v139 ∨ v140)
    (c1187 : ¬v141 ∨ ¬v53)
    (c1188 : ¬v141 ∨ ¬v54)
    (c1189 : ¬v141 ∨ ¬v55)
    (c1190 : ¬v141 ∨ ¬v56)
    (c1191 : ¬v141 ∨ ¬v57)
    (c1192 : ¬v141 ∨ ¬v58)
    (c1193 : ¬v141 ∨ ¬v59)
    (c1194 : ¬v142 ∨ v53)
    (c1195 : ¬v142 ∨ v59)
    (c1196 : ¬v142 ∨ ¬v54)
    (c1197 : ¬v142 ∨ ¬v55)
    (c1198 : ¬v142 ∨ ¬v56)
    (c1199 : ¬v142 ∨ ¬v57)
    (c1200 : ¬v142 ∨ ¬v58)
    (c1201 : ¬v143 ∨ v54)
    (c1202 : ¬v143 ∨ v58)
    (c1203 : ¬v143 ∨ ¬v55)
    (c1204 : ¬v143 ∨ ¬v56)
    (c1205 : ¬v143 ∨ ¬v57)
    (c1206 : ¬v144 ∨ v55)
    (c1207 : ¬v144 ∨ v57)
    (c1208 : ¬v144 ∨ ¬v56)
    (c1209 : v97 ∨ v141 ∨ v142 ∨ v143 ∨ v144)
    (c1210 : ¬v145 ∨ v58)
    (c1211 : ¬v145 ∨ v60)
    (c1212 : ¬v145 ∨ ¬v59)
    (c1213 : v103 ∨ v145)
    : False := by
  have lm2 : v15 ∨ v16 ∨ v17 ∨ ¬v18 ∨ ¬v43 := by
    by_cases hpos_0 : v15
    · exact Or.inl hpos_0
    · have h_lm2_0 : ¬v15 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v16
      · exact Or.inl hpos_1
      · have h_lm2_1 : ¬v16 := hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : v17
        · exact Or.inl hpos_2
        · have h_lm2_2 : ¬v17 := hpos_2
          refine Or.inr ?_
          by_cases hpos_3 : ¬v18
          · exact Or.inl hpos_3
          · have h_lm2_3 : v18 := not_not.mp hpos_3
            refine Or.inr ?_
            intro h_lm2_4
            have u_lm2_0 : v14 := (c2.elim id (fun r_0 => ((h_lm2_0 r_0)).elim))
            exact (c116.elim (fun hl => ((hl u_lm2_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm2_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm2_4)).elim) (fun r_2 => (r_2.elim (fun hl => ((h_lm2_0 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((h_lm2_1 hl)).elim) (fun r_4 => (h_lm2_2 r_4)))))))))))
  have lm3 : ¬v15 ∨ v17 ∨ ¬v57 ∨ ¬v18 ∨ v16 := by
    by_cases hpos_0 : ¬v15
    · exact Or.inl hpos_0
    · have h_lm3_0 : v15 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v17
      · exact Or.inl hpos_1
      · have h_lm3_1 : ¬v17 := hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v57
        · exact Or.inl hpos_2
        · have h_lm3_2 : v57 := not_not.mp hpos_2
          refine Or.inr ?_
          by_cases hpos_3 : ¬v18
          · exact Or.inl hpos_3
          · have h_lm3_3 : v18 := not_not.mp hpos_3
            refine Or.inr ?_
            by_contra h_lm3_4
            have u_lm3_0 : ¬v44 := (c124.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm3_3)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((h_lm3_4 hl)).elim) (fun r_3 => (h_lm3_1 r_3)))).elim))))))
            have u_lm3_1 : v45 := (c4.elim (fun hl => ((u_lm3_0 hl)).elim) (fun r_0 => r_0))
            have u_lm3_2 : ¬v14 := (c165.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm3_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm3_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm3_2)).elim) (fun r_3 => (r_3.elim (fun hl => ((h_lm3_4 hl)).elim) (fun r_4 => (h_lm3_1 r_4)))))))))).elim))
            have u_lm3_3 : v105 := (c990.elim (fun hl => ((u_lm3_2 hl)).elim) (fun r_0 => r_0))
            have u_lm3_4 : v1 := (c988.elim (fun hl => ((hl u_lm3_3)).elim) (fun r_0 => r_0))
            have u_lm3_5 : v2 := (c989.elim (fun hl => ((hl u_lm3_3)).elim) (fun r_0 => r_0))
            have u_lm3_6 : ¬v106 := (c993.elim id (fun r_0 => ((r_0 u_lm3_5)).elim))
            have u_lm3_7 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm3_5)).elim))
            have u_lm3_8 : v108 := (c1001.elim (fun hl => ((h_lm3_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm3_7 hl)).elim) (fun r_1 => r_1))))
            have u_lm3_9 : v3 := (c1000.elim (fun hl => ((hl u_lm3_8)).elim) (fun r_0 => r_0))
            have u_lm3_10 : ¬v4 := (c27.elim (fun hl => ((hl u_lm3_9)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm3_3)).elim))))
            have u_lm3_11 : ¬v28 := (c43.elim (fun hl => ((hl u_lm3_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm3_5)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm3_9)).elim) (fun r_2 => r_2))))))
            have u_lm3_12 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm3_5)).elim))
            have u_lm3_13 : ¬v110 := (c1008.elim id (fun r_0 => ((u_lm3_10 r_0)).elim))
            exact (c1010.elim (fun hl => ((h_lm3_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm3_12 hl)).elim) (fun r_1 => (u_lm3_13 r_1)))))
  have lm4 : v17 ∨ ¬v45 ∨ ¬v18 ∨ ¬v43 ∨ ¬v57 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm4_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v45
      · exact Or.inl hpos_1
      · have h_lm4_1 : v45 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v18
        · exact Or.inl hpos_2
        · have h_lm4_2 : v18 := not_not.mp hpos_2
          refine Or.inr ?_
          by_cases hpos_3 : ¬v43
          · exact Or.inl hpos_3
          · have h_lm4_3 : v43 := not_not.mp hpos_3
            refine Or.inr ?_
            intro h_lm4_4
            have u_lm4_0 : ¬v16 := (c130.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm4_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm4_1)).elim) (fun r_2 => (h_lm4_0 r_2)))))).elim))
            have u_lm4_1 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm4_0 r_0)).elim))
            have u_lm4_2 : ¬v117 := (c1038.elim id (fun r_0 => ((h_lm4_0 r_0)).elim))
            have u_lm4_3 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm4_0 r_0)).elim))
            have u_lm4_4 : ¬v119 := (c1050.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_5 : ¬v121 := (c1057.elim id (fun r_0 => ((h_lm4_0 r_0)).elim))
            have u_lm4_6 : ¬v122 := (c1066.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_7 : ¬v123 := (c1073.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_8 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm4_0 r_0)).elim))
            have u_lm4_9 : ¬v126 := (c1087.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_10 : ¬v127 := (c1095.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_11 : ¬v128 := (c1101.elim id (fun r_0 => ((r_0 h_lm4_2)).elim))
            have u_lm4_12 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm4_0 r_0)).elim))
            have u_lm4_13 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 h_lm4_3)).elim))
            have u_lm4_14 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 h_lm4_3)).elim))
            have u_lm4_15 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 h_lm4_3)).elim))
            have u_lm4_16 : ¬v138 := (c1176.elim id (fun r_0 => ((r_0 h_lm4_3)).elim))
            have u_lm4_17 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 h_lm4_3)).elim))
            have u_lm4_18 : ¬v141 := (c1191.elim id (fun r_0 => ((r_0 h_lm4_4)).elim))
            have u_lm4_19 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 h_lm4_4)).elim))
            have u_lm4_20 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 h_lm4_4)).elim))
            have u_lm4_21 : v15 := (lm2.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm4_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((h_lm4_0 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm4_2)).elim) (fun r_3 => (r_3 h_lm4_3)))))))).elim))
            exact (lm3.elim (fun hl => ((hl u_lm4_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((h_lm4_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm4_4)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm4_2)).elim) (fun r_3 => (u_lm4_0 r_3)))))))))
  have lm5 : v16 ∨ ¬v17 ∨ ¬v18 ∨ ¬v42 ∨ ¬v60 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm5_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v17
      · exact Or.inl hpos_1
      · have h_lm5_1 : v17 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v18
        · exact Or.inl hpos_2
        · have h_lm5_2 : v18 := not_not.mp hpos_2
          refine Or.inr ?_
          by_cases hpos_3 : ¬v42
          · exact Or.inl hpos_3
          · have h_lm5_3 : v42 := not_not.mp hpos_3
            refine Or.inr ?_
            intro h_lm5_4
            have u_lm5_0 : ¬v46 := (c134.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm5_2)).elim) (fun r_1 => r_1))))
            have u_lm5_1 : ¬v15 := (c178.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm5_2)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm5_4)).elim) (fun r_3 => (h_lm5_0 r_3)))))))).elim))
            have u_lm5_2 : v14 := (c2.elim id (fun r_0 => ((u_lm5_1 r_0)).elim))
            exact (c115.elim (fun hl => ((hl u_lm5_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm5_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm5_3)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm5_1 hl)).elim) (fun r_3 => (h_lm5_0 r_3)))))))))
  have lm6 : ¬v16 ∨ v15 ∨ ¬v17 ∨ ¬v57 := by
    by_cases hpos_0 : ¬v16
    · exact Or.inl hpos_0
    · have h_lm6_0 : v16 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v15
      · exact Or.inl hpos_1
      · have h_lm6_1 : ¬v15 := hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v17
        · exact Or.inl hpos_2
        · have h_lm6_2 : v17 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm6_3
          have u_lm6_0 : v14 := (c2.elim id (fun r_0 => ((h_lm6_1 r_0)).elim))
          exact (c169.elim (fun hl => ((hl u_lm6_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm6_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm6_2)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm6_3)).elim) (fun r_3 => (h_lm6_1 r_3)))))))))
  have lm8 : ¬v16 ∨ ¬v17 ∨ ¬v42 ∨ ¬v57 := by
    by_cases hpos_0 : ¬v16
    · exact Or.inl hpos_0
    · have h_lm8_0 : v16 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v17
      · exact Or.inl hpos_1
      · have h_lm8_1 : v17 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v42
        · exact Or.inl hpos_2
        · have h_lm8_2 : v42 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm8_3
          have u_lm8_0 : ¬v15 := (c122.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_1 => (r_1 h_lm8_2)))).elim))
          exact (lm6.elim (fun hl => ((hl h_lm8_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm8_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm8_1)).elim) (fun r_2 => (r_2 h_lm8_3)))))))
  have lm9 : ¬v17 ∨ ¬v140 ∨ ¬v57 := by
    by_cases hpos_0 : ¬v17
    · exact Or.inl hpos_0
    · have h_lm9_0 : v17 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v140
      · exact Or.inl hpos_1
      · have h_lm9_1 : v140 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm9_2
        have u_lm9_0 : ¬v116 := (c1036.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_1 : ¬v119 := (c1049.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_2 : ¬v120 := (c1055.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_3 : ¬v122 := (c1065.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_4 : ¬v123 := (c1072.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_5 : ¬v124 := (c1077.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_6 : ¬v126 := (c1086.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_7 : ¬v127 := (c1094.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_8 : ¬v128 := (c1100.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_9 : ¬v129 := (c1104.elim id (fun r_0 => ((r_0 h_lm9_0)).elim))
        have u_lm9_10 : v45 := (c1105.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm9_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm9_7 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm9_8 hl)).elim) (fun r_3 => (u_lm9_9 r_3)))))))).elim))
        have u_lm9_11 : ¬v135 := (c1151.elim id (fun r_0 => ((r_0 u_lm9_10)).elim))
        have u_lm9_12 : ¬v136 := (c1162.elim id (fun r_0 => ((r_0 u_lm9_10)).elim))
        have u_lm9_13 : ¬v137 := (c1171.elim id (fun r_0 => ((r_0 u_lm9_10)).elim))
        have u_lm9_14 : v42 := (c1182.elim (fun hl => ((hl h_lm9_1)).elim) (fun r_0 => r_0))
        have u_lm9_15 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm9_14)).elim))
        have u_lm9_16 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm9_14)).elim))
        have u_lm9_17 : v43 := (c1183.elim (fun hl => ((hl h_lm9_1)).elim) (fun r_0 => r_0))
        have u_lm9_18 : ¬v72 := (c722.elim (fun hl => ((hl u_lm9_14)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm9_17)).elim) (fun r_1 => r_1))))
        have u_lm9_19 : ¬v141 := (c1191.elim id (fun r_0 => ((r_0 h_lm9_2)).elim))
        have u_lm9_20 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 h_lm9_2)).elim))
        have u_lm9_21 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 h_lm9_2)).elim))
        have u_lm9_22 : ¬v16 := (lm8.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm9_14)).elim) (fun r_2 => (r_2 h_lm9_2)))))).elim))
        have u_lm9_23 : ¬v15 := (c123.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm9_17)).elim) (fun r_2 => (u_lm9_22 r_2)))))).elim))
        have u_lm9_24 : v14 := (c2.elim id (fun r_0 => ((u_lm9_23 r_0)).elim))
        exact (c115.elim (fun hl => ((hl u_lm9_24)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm9_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm9_14)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm9_23 hl)).elim) (fun r_3 => (u_lm9_22 r_3)))))))))
  have lm10 : ¬v106 ∨ v16 := by
    by_cases hpos_0 : ¬v106
    · exact Or.inl hpos_0
    · have h_lm10_0 : v106 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm10_1
      have u_lm10_0 : v1 := (c991.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_0 => r_0))
      have u_lm10_1 : v3 := (c992.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_0 => r_0))
      have u_lm10_2 : ¬v2 := (c993.elim (fun hl => ((hl h_lm10_0)).elim) (fun r_0 => r_0))
      have u_lm10_3 : ¬v15 := (c8.elim (fun hl => ((hl u_lm10_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm10_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm10_2 r_2)).elim))))))
      have u_lm10_4 : v14 := (c2.elim id (fun r_0 => ((u_lm10_3 r_0)).elim))
      have u_lm10_5 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm10_2 r_0)).elim))
      have u_lm10_6 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 u_lm10_1)).elim))
      have u_lm10_7 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm10_2 r_0)).elim))
      exact (c1001.elim (fun hl => ((h_lm10_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm10_6 hl)).elim) (fun r_1 => (u_lm10_7 r_1)))))
  have lm11 : ¬v107 ∨ v17 := by
    by_cases hpos_0 : ¬v107
    · exact Or.inl hpos_0
    · have h_lm11_0 : v107 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm11_1
      have u_lm11_0 : v1 := (c995.elim (fun hl => ((hl h_lm11_0)).elim) (fun r_0 => r_0))
      have u_lm11_1 : v4 := (c996.elim (fun hl => ((hl h_lm11_0)).elim) (fun r_0 => r_0))
      have u_lm11_2 : ¬v2 := (c997.elim (fun hl => ((hl h_lm11_0)).elim) (fun r_0 => r_0))
      have u_lm11_3 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm11_2 r_0)).elim))
      have u_lm11_4 : v14 := (c990.elim id (fun r_0 => ((u_lm11_3 r_0)).elim))
      have u_lm11_5 : ¬v3 := (c998.elim (fun hl => ((hl h_lm11_0)).elim) (fun r_0 => r_0))
      have u_lm11_6 : ¬v16 := (c9.elim (fun hl => ((hl u_lm11_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((u_lm11_2 hl)).elim) (fun r_3 => (u_lm11_5 r_3)))).elim))))))
      have u_lm11_7 : ¬v106 := (c992.elim id (fun r_0 => ((u_lm11_5 r_0)).elim))
      have u_lm11_8 : v15 := (c994.elim id (fun r_0 => ((u_lm11_7 r_0)).elim))
      have u_lm11_9 : ¬v40 := (c113.elim (fun hl => ((hl u_lm11_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm11_8)).elim) (fun r_1 => r_1))))
      have u_lm11_10 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm11_2 r_0)).elim))
      have u_lm11_11 : ¬v109 := (c1006.elim id (fun r_0 => ((r_0 u_lm11_1)).elim))
      have u_lm11_12 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm11_2 r_0)).elim))
      exact (c1010.elim (fun hl => ((h_lm11_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm11_11 hl)).elim) (fun r_1 => (u_lm11_12 r_1)))))
  have lm12 : ¬v108 ∨ v17 := by
    by_cases hpos_0 : ¬v108
    · exact Or.inl hpos_0
    · have h_lm12_0 : v108 := not_not.mp hpos_0
      refine Or.inr ?_
      by_contra h_lm12_1
      have u_lm12_0 : v2 := (c999.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_0 => r_0))
      have u_lm12_1 : ¬v106 := (c993.elim id (fun r_0 => ((r_0 u_lm12_0)).elim))
      have u_lm12_2 : v15 := (c994.elim id (fun r_0 => ((u_lm12_1 r_0)).elim))
      have u_lm12_3 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm12_0)).elim))
      have u_lm12_4 : v3 := (c1000.elim (fun hl => ((hl h_lm12_0)).elim) (fun r_0 => r_0))
      have u_lm12_5 : ¬v16 := (c18.elim (fun hl => ((hl u_lm12_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm12_4)).elim) (fun r_1 => r_1))))
      have u_lm12_6 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm12_0)).elim))
      have u_lm12_7 : ¬v110 := (c1009.elim id (fun r_0 => ((r_0 u_lm12_4)).elim))
      exact (c1010.elim (fun hl => ((h_lm12_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm12_6 hl)).elim) (fun r_1 => (u_lm12_7 r_1)))))
  have lm13 : ¬v140 ∨ ¬v57 := by
    by_cases hpos_0 : ¬v140
    · exact Or.inl hpos_0
    · have h_lm13_0 : v140 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm13_1
      have u_lm13_0 : v42 := (c1182.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_0 => r_0))
      have u_lm13_1 : ¬v135 := (c1148.elim id (fun r_0 => ((r_0 u_lm13_0)).elim))
      have u_lm13_2 : ¬v136 := (c1159.elim id (fun r_0 => ((r_0 u_lm13_0)).elim))
      have u_lm13_3 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm13_0)).elim))
      have u_lm13_4 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm13_0)).elim))
      have u_lm13_5 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm13_0)).elim))
      have u_lm13_6 : v43 := (c1183.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_0 => r_0))
      have u_lm13_7 : ¬v72 := (c722.elim (fun hl => ((hl u_lm13_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_6)).elim) (fun r_1 => r_1))))
      have u_lm13_8 : ¬v141 := (c1191.elim id (fun r_0 => ((r_0 h_lm13_1)).elim))
      have u_lm13_9 : ¬v142 := (c1199.elim id (fun r_0 => ((r_0 h_lm13_1)).elim))
      have u_lm13_10 : ¬v143 := (c1205.elim id (fun r_0 => ((r_0 h_lm13_1)).elim))
      have u_lm13_11 : ¬v17 := (lm9.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm13_0)).elim) (fun r_1 => (r_1 h_lm13_1)))).elim))
      have u_lm13_12 : ¬v117 := (c1038.elim id (fun r_0 => ((u_lm13_11 r_0)).elim))
      have u_lm13_13 : ¬v121 := (c1057.elim id (fun r_0 => ((u_lm13_11 r_0)).elim))
      have u_lm13_14 : ¬v125 := (c1079.elim id (fun r_0 => ((u_lm13_11 r_0)).elim))
      have u_lm13_15 : ¬v107 := (lm11.elim id (fun r_0 => ((u_lm13_11 r_0)).elim))
      have u_lm13_16 : ¬v108 := (lm12.elim id (fun r_0 => ((u_lm13_11 r_0)).elim))
      have u_lm13_17 : v16 := (c1001.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm13_15 hl)).elim) (fun r_1 => (u_lm13_16 r_1)))).elim))
      have u_lm13_18 : ¬v15 := (c122.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm13_17)).elim) (fun r_1 => (r_1 u_lm13_0)))).elim))
      have u_lm13_19 : v14 := (c2.elim id (fun r_0 => ((u_lm13_18 r_0)).elim))
      have u_lm13_20 : ¬v41 := (c114.elim (fun hl => ((hl u_lm13_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm13_17)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm13_18 r_2)).elim))))))
      have u_lm13_21 : v106 := (c994.elim (fun hl => ((u_lm13_18 hl)).elim) (fun r_0 => r_0))
      have u_lm13_22 : v1 := (c991.elim (fun hl => ((hl u_lm13_21)).elim) (fun r_0 => r_0))
      have u_lm13_23 : ¬v2 := (c7.elim (fun hl => ((hl u_lm13_22)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm13_19)).elim))))
      have u_lm13_24 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm13_23 r_0)).elim))
      have u_lm13_25 : v3 := (c992.elim (fun hl => ((hl u_lm13_21)).elim) (fun r_0 => r_0))
      have u_lm13_26 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm13_25)).elim))
      have u_lm13_27 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm13_23 r_0)).elim))
      exact (c1010.elim (fun hl => ((u_lm13_11 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm13_26 hl)).elim) (fun r_1 => (u_lm13_27 r_1)))))
  have lm14 : ¬v130 := by
    intro h_lm14_0
    have u_lm14_0 : v25 := (c1106.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_1 : v35 := (c1107.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_2 : ¬v26 := (c1108.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_3 : ¬v27 := (c1109.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_4 : ¬v28 := (c1110.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_5 : ¬v29 := (c1111.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_6 : ¬v30 := (c1112.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => r_0))
    have u_lm14_7 : v31 := (c3.elim (fun hl => ((u_lm14_6 hl)).elim) (fun r_0 => r_0))
    exact (c1113.elim (fun hl => ((hl h_lm14_0)).elim) (fun r_0 => (r_0 u_lm14_7)))
  have lm15 : ¬v131 := by
    intro h_lm15_0
    have u_lm15_0 : v26 := (c1117.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_1 : ¬v130 := (c1108.elim id (fun r_0 => ((r_0 u_lm15_0)).elim))
    have u_lm15_2 : v34 := (c1118.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_3 : ¬v27 := (c1119.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_4 : ¬v28 := (c1120.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_5 : ¬v29 := (c1121.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_6 : ¬v30 := (c1122.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => r_0))
    have u_lm15_7 : v31 := (c3.elim (fun hl => ((u_lm15_6 hl)).elim) (fun r_0 => r_0))
    exact (c1123.elim (fun hl => ((hl h_lm15_0)).elim) (fun r_0 => (r_0 u_lm15_7)))
  have lm16 : ¬v132 := by
    intro h_lm16_0
    have u_lm16_0 : v27 := (c1126.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => r_0))
    have u_lm16_1 : ¬v130 := (c1109.elim id (fun r_0 => ((r_0 u_lm16_0)).elim))
    have u_lm16_2 : ¬v131 := (c1119.elim id (fun r_0 => ((r_0 u_lm16_0)).elim))
    have u_lm16_3 : v33 := (c1127.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => r_0))
    have u_lm16_4 : ¬v28 := (c1128.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => r_0))
    have u_lm16_5 : ¬v29 := (c1129.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => r_0))
    have u_lm16_6 : ¬v30 := (c1130.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => r_0))
    have u_lm16_7 : v31 := (c3.elim (fun hl => ((u_lm16_6 hl)).elim) (fun r_0 => r_0))
    exact (c1131.elim (fun hl => ((hl h_lm16_0)).elim) (fun r_0 => (r_0 u_lm16_7)))
  have lm17 : ¬v133 := by
    intro h_lm17_0
    have u_lm17_0 : v28 := (c1133.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => r_0))
    have u_lm17_1 : ¬v130 := (c1110.elim id (fun r_0 => ((r_0 u_lm17_0)).elim))
    have u_lm17_2 : ¬v131 := (c1120.elim id (fun r_0 => ((r_0 u_lm17_0)).elim))
    have u_lm17_3 : ¬v132 := (c1128.elim id (fun r_0 => ((r_0 u_lm17_0)).elim))
    have u_lm17_4 : v32 := (c1134.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => r_0))
    have u_lm17_5 : ¬v29 := (c1135.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => r_0))
    have u_lm17_6 : ¬v30 := (c1136.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => r_0))
    have u_lm17_7 : v31 := (c3.elim (fun hl => ((u_lm17_6 hl)).elim) (fun r_0 => r_0))
    exact (c1137.elim (fun hl => ((hl h_lm17_0)).elim) (fun r_0 => (r_0 u_lm17_7)))
  have lm18 : ¬v16 ∨ ¬v144 ∨ ¬v29 := by
    by_cases hpos_0 : ¬v16
    · exact Or.inl hpos_0
    · have h_lm18_0 : v16 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v144
      · exact Or.inl hpos_1
      · have h_lm18_1 : v144 := not_not.mp hpos_1
        refine Or.inr ?_
        intro h_lm18_2
        have u_lm18_0 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_1 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_2 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_3 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_4 : ¬v121 := (c1058.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_5 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_3 hl)).elim) (fun r_2 => (u_lm18_4 r_2)))))).elim))
        have u_lm18_6 : ¬v122 := (c1064.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_7 : ¬v123 := (c1071.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_8 : ¬v124 := (c1076.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_9 : ¬v126 := (c1085.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_10 : ¬v127 := (c1093.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_11 : ¬v128 := (c1099.elim id (fun r_0 => ((r_0 h_lm18_0)).elim))
        have u_lm18_12 : ¬v130 := (c1111.elim id (fun r_0 => ((r_0 h_lm18_2)).elim))
        have u_lm18_13 : ¬v131 := (c1121.elim id (fun r_0 => ((r_0 h_lm18_2)).elim))
        have u_lm18_14 : ¬v132 := (c1129.elim id (fun r_0 => ((r_0 h_lm18_2)).elim))
        have u_lm18_15 : ¬v133 := (c1135.elim id (fun r_0 => ((r_0 h_lm18_2)).elim))
        have u_lm18_16 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 u_lm18_5)).elim))
        have u_lm18_17 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 u_lm18_5)).elim))
        have u_lm18_18 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm18_5)).elim))
        have u_lm18_19 : ¬v138 := (c1176.elim id (fun r_0 => ((r_0 u_lm18_5)).elim))
        have u_lm18_20 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm18_5)).elim))
        have u_lm18_21 : v55 := (c1206.elim (fun hl => ((hl h_lm18_1)).elim) (fun r_0 => r_0))
        have u_lm18_22 : ¬v141 := (c1189.elim id (fun r_0 => ((r_0 u_lm18_21)).elim))
        have u_lm18_23 : ¬v142 := (c1197.elim id (fun r_0 => ((r_0 u_lm18_21)).elim))
        have u_lm18_24 : ¬v143 := (c1203.elim id (fun r_0 => ((r_0 u_lm18_21)).elim))
        have u_lm18_25 : v57 := (c1207.elim (fun hl => ((hl h_lm18_1)).elim) (fun r_0 => r_0))
        have u_lm18_26 : ¬v56 := (c1208.elim (fun hl => ((hl h_lm18_1)).elim) (fun r_0 => r_0))
        have u_lm18_27 : ¬v97 := (c974.elim (fun hl => ((hl u_lm18_21)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_25)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm18_26 r_2)).elim))))))
        have u_lm18_28 : ¬v140 := (lm13.elim id (fun r_0 => ((r_0 u_lm18_25)).elim))
        have u_lm18_29 : v72 := (c1184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm18_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_17 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm18_18 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm18_19 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm18_20 hl)).elim) (fun r_5 => (u_lm18_28 r_5)))))))))))).elim))
        have u_lm18_30 : ¬v42 := (c722.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm18_5)).elim) (fun r_1 => (r_1 u_lm18_29)))).elim))
        have u_lm18_31 : v118 := (c1043.elim (fun hl => ((u_lm18_30 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm18_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm18_1 hl)).elim) (fun r_2 => r_2))))))
        have u_lm18_32 : v15 := (c1041.elim (fun hl => ((hl u_lm18_31)).elim) (fun r_0 => r_0))
        have u_lm18_33 : ¬v14 := (c163.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm18_32)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm18_0)).elim) (fun r_2 => (r_2 u_lm18_21)))))).elim))
        have u_lm18_34 : v105 := (c990.elim (fun hl => ((u_lm18_33 hl)).elim) (fun r_0 => r_0))
        have u_lm18_35 : v1 := (c988.elim (fun hl => ((hl u_lm18_34)).elim) (fun r_0 => r_0))
        have u_lm18_36 : v2 := (c989.elim (fun hl => ((hl u_lm18_34)).elim) (fun r_0 => r_0))
        have u_lm18_37 : ¬v3 := (c18.elim (fun hl => ((hl u_lm18_36)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm18_0)).elim))))
        have u_lm18_38 : v4 := (c1.elim (fun hl => ((u_lm18_37 hl)).elim) (fun r_0 => r_0))
        exact (c44.elim (fun hl => ((hl u_lm18_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm18_36)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm18_38)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm18_2)).elim) (fun r_3 => (u_lm18_37 r_3)))))))))
  have lm19 : v3 ∨ v18 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm19_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      by_contra h_lm19_1
      have u_lm19_0 : v4 := (c1.elim (fun hl => ((h_lm19_0 hl)).elim) (fun r_0 => r_0))
      have u_lm19_1 : ¬v106 := (c992.elim id (fun r_0 => ((h_lm19_0 r_0)).elim))
      have u_lm19_2 : v15 := (c994.elim id (fun r_0 => ((u_lm19_1 r_0)).elim))
      have u_lm19_3 : ¬v108 := (c1000.elim id (fun r_0 => ((h_lm19_0 r_0)).elim))
      have u_lm19_4 : ¬v109 := (c1006.elim id (fun r_0 => ((r_0 u_lm19_0)).elim))
      have u_lm19_5 : ¬v111 := (c1015.elim id (fun r_0 => ((r_0 u_lm19_0)).elim))
      have u_lm19_6 : ¬v112 := (c1020.elim id (fun r_0 => ((r_0 u_lm19_0)).elim))
      have u_lm19_7 : ¬v113 := (c1021.elim id (fun r_0 => ((h_lm19_0 r_0)).elim))
      exact (c1023.elim (fun hl => ((h_lm19_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm19_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm19_6 hl)).elim) (fun r_2 => (u_lm19_7 r_2)))))))
  have lm20 : ¬v144 ∨ ¬v145 := by
    by_cases hpos_0 : ¬v144
    · exact Or.inl hpos_0
    · have h_lm20_0 : v144 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm20_1
      have u_lm20_0 : v55 := (c1206.elim (fun hl => ((hl h_lm20_0)).elim) (fun r_0 => r_0))
      have u_lm20_1 : ¬v141 := (c1189.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
      have u_lm20_2 : ¬v142 := (c1197.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
      have u_lm20_3 : ¬v143 := (c1203.elim id (fun r_0 => ((r_0 u_lm20_0)).elim))
      have u_lm20_4 : v57 := (c1207.elim (fun hl => ((hl h_lm20_0)).elim) (fun r_0 => r_0))
      have u_lm20_5 : ¬v56 := (c1208.elim (fun hl => ((hl h_lm20_0)).elim) (fun r_0 => r_0))
      have u_lm20_6 : ¬v97 := (c974.elim (fun hl => ((hl u_lm20_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_4)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm20_5 r_2)).elim))))))
      have u_lm20_7 : v58 := (c1210.elim (fun hl => ((hl h_lm20_1)).elim) (fun r_0 => r_0))
      have u_lm20_8 : ¬v100 := (c982.elim (fun hl => ((hl u_lm20_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_7)).elim) (fun r_1 => r_1))))
      have u_lm20_9 : v60 := (c1211.elim (fun hl => ((hl h_lm20_1)).elim) (fun r_0 => r_0))
      have u_lm20_10 : ¬v59 := (c1212.elim (fun hl => ((hl h_lm20_1)).elim) (fun r_0 => r_0))
      have u_lm20_11 : ¬v103 := (c986.elim (fun hl => ((hl u_lm20_7)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_9)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm20_10 r_2)).elim))))))
      have u_lm20_12 : ¬v140 := (lm13.elim id (fun r_0 => ((r_0 u_lm20_4)).elim))
      have u_lm20_13 : ¬v130 := lm14
      have u_lm20_14 : ¬v131 := lm15
      have u_lm20_15 : ¬v132 := lm16
      have u_lm20_16 : ¬v133 := lm17
      have u_lm20_17 : v134 := (c1141.elim (fun hl => ((u_lm20_10 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm20_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_14 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm20_15 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm20_16 hl)).elim) (fun r_4 => r_4))))))))))
      have u_lm20_18 : v29 := (c1138.elim (fun hl => ((hl u_lm20_17)).elim) (fun r_0 => r_0))
      have u_lm20_19 : ¬v30 := (c442.elim (fun hl => ((hl u_lm20_18)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm20_7)).elim))))
      have u_lm20_20 : v31 := (c3.elim (fun hl => ((u_lm20_19 hl)).elim) (fun r_0 => r_0))
      have u_lm20_21 : ¬v16 := (lm18.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm20_0)).elim) (fun r_1 => (r_1 u_lm20_18)))).elim))
      have u_lm20_22 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm20_21 r_0)).elim))
      have u_lm20_23 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm20_21 r_0)).elim))
      have u_lm20_24 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm20_21 r_0)).elim))
      have u_lm20_25 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm20_21 r_0)).elim))
      have u_lm20_26 : ¬v106 := (lm10.elim id (fun r_0 => ((u_lm20_21 r_0)).elim))
      have u_lm20_27 : v15 := (c994.elim id (fun r_0 => ((u_lm20_26 r_0)).elim))
      have u_lm20_28 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_29 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_30 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_28 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_29 hl)).elim) (fun r_2 => (u_lm20_23 r_2)))))).elim))
      have u_lm20_31 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_32 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_33 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_34 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_35 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_36 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm20_27)).elim))
      have u_lm20_37 : ¬v135 := (c1148.elim id (fun r_0 => ((r_0 u_lm20_30)).elim))
      have u_lm20_38 : ¬v136 := (c1159.elim id (fun r_0 => ((r_0 u_lm20_30)).elim))
      have u_lm20_39 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm20_30)).elim))
      have u_lm20_40 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm20_30)).elim))
      have u_lm20_41 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm20_30)).elim))
      have u_lm20_42 : v72 := (c1184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_37 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_38 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm20_39 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm20_40 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm20_41 hl)).elim) (fun r_5 => (u_lm20_12 r_5)))))))))))).elim))
      have u_lm20_43 : ¬v43 := (c722.elim (fun hl => ((hl u_lm20_30)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm20_42)).elim))))
      have u_lm20_44 : v121 := (c1059.elim (fun hl => ((u_lm20_43 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm20_31 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_32 hl)).elim) (fun r_2 => r_2))))))
      have u_lm20_45 : v17 := (c1057.elim (fun hl => ((hl u_lm20_44)).elim) (fun r_0 => r_0))
      have u_lm20_46 : ¬v18 := (c178.elim (fun hl => ((hl u_lm20_27)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_45)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm20_9)).elim) (fun r_3 => (u_lm20_21 r_3)))).elim))))))
      have u_lm20_47 : ¬v124 := (c1075.elim id (fun r_0 => ((u_lm20_46 r_0)).elim))
      have u_lm20_48 : v44 := (c1080.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_33 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_34 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm20_47 hl)).elim) (fun r_3 => (u_lm20_24 r_3)))))))).elim))
      have u_lm20_49 : ¬v73 := (c723.elim (fun hl => ((hl u_lm20_30)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_48)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm20_43 r_2)).elim))))))
      have u_lm20_50 : ¬v128 := (c1100.elim id (fun r_0 => ((r_0 u_lm20_45)).elim))
      have u_lm20_51 : v45 := (c1105.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm20_35 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_36 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm20_50 hl)).elim) (fun r_3 => (u_lm20_25 r_3)))))))).elim))
      have u_lm20_52 : ¬v76 := (c733.elim (fun hl => ((hl u_lm20_48)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_51)).elim) (fun r_1 => r_1))))
      have u_lm20_53 : v3 := (lm19.elim id (fun r_0 => ((u_lm20_46 r_0)).elim))
      have u_lm20_54 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 u_lm20_53)).elim))
      have u_lm20_55 : v108 := (c1001.elim (fun hl => ((u_lm20_21 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm20_54 hl)).elim) (fun r_1 => r_1))))
      have u_lm20_56 : v2 := (c999.elim (fun hl => ((hl u_lm20_55)).elim) (fun r_0 => r_0))
      have u_lm20_57 : ¬v4 := (c68.elim (fun hl => ((hl u_lm20_56)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm20_53)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm20_20)).elim))))))
      have u_lm20_58 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm20_56)).elim))
      have u_lm20_59 : ¬v110 := (c1008.elim id (fun r_0 => ((u_lm20_57 r_0)).elim))
      have u_lm20_60 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm20_56)).elim))
      have u_lm20_61 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm20_53)).elim))
      have u_lm20_62 : ¬v113 := (c1022.elim id (fun r_0 => ((u_lm20_57 r_0)).elim))
      exact (c1023.elim (fun hl => ((u_lm20_46 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm20_60 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm20_61 hl)).elim) (fun r_2 => (u_lm20_62 r_2)))))))
  have lm21 : ¬v3 ∨ v16 ∨ ¬v145 := by
    by_cases hpos_0 : ¬v3
    · exact Or.inl hpos_0
    · have h_lm21_0 : v3 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v16
      · exact Or.inl hpos_1
      · have h_lm21_1 : ¬v16 := hpos_1
        refine Or.inr ?_
        intro h_lm21_2
        have u_lm21_0 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 h_lm21_0)).elim))
        have u_lm21_1 : v108 := (c1001.elim (fun hl => ((h_lm21_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm21_0 hl)).elim) (fun r_1 => r_1))))
        have u_lm21_2 : v2 := (c999.elim (fun hl => ((hl u_lm21_1)).elim) (fun r_0 => r_0))
        have u_lm21_3 : ¬v106 := (c993.elim id (fun r_0 => ((r_0 u_lm21_2)).elim))
        have u_lm21_4 : v15 := (c994.elim id (fun r_0 => ((u_lm21_3 r_0)).elim))
        have u_lm21_5 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm21_2)).elim))
        have u_lm21_6 : ¬v110 := (c1009.elim id (fun r_0 => ((r_0 h_lm21_0)).elim))
        have u_lm21_7 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_5 hl)).elim) (fun r_1 => (u_lm21_6 r_1)))).elim))
        have u_lm21_8 : ¬v43 := (c123.elim (fun hl => ((hl u_lm21_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_7)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm21_1 r_2)).elim))))))
        have u_lm21_9 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm21_2)).elim))
        have u_lm21_10 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 h_lm21_0)).elim))
        have u_lm21_11 : ¬v114 := (c1025.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
        have u_lm21_12 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_13 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_14 : ¬v118 := (c1042.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
        have u_lm21_15 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_13 hl)).elim) (fun r_2 => (u_lm21_14 r_2)))))).elim))
        have u_lm21_16 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_17 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_18 : v121 := (c1059.elim (fun hl => ((u_lm21_8 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm21_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_17 hl)).elim) (fun r_2 => r_2))))))
        have u_lm21_19 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_20 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_21 : ¬v124 := (c1077.elim id (fun r_0 => ((r_0 u_lm21_7)).elim))
        have u_lm21_22 : ¬v125 := (c1078.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
        have u_lm21_23 : v44 := (c1080.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_19 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_20 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm21_21 hl)).elim) (fun r_3 => (u_lm21_22 r_3)))))))).elim))
        have u_lm21_24 : ¬v73 := (c723.elim (fun hl => ((hl u_lm21_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_23)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm21_8 r_2)).elim))))))
        have u_lm21_25 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_26 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm21_4)).elim))
        have u_lm21_27 : ¬v128 := (c1100.elim id (fun r_0 => ((r_0 u_lm21_7)).elim))
        have u_lm21_28 : ¬v129 := (c1102.elim id (fun r_0 => ((h_lm21_1 r_0)).elim))
        have u_lm21_29 : v45 := (c1105.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_25 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_26 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm21_27 hl)).elim) (fun r_3 => (u_lm21_28 r_3)))))))).elim))
        have u_lm21_30 : ¬v76 := (c733.elim (fun hl => ((hl u_lm21_23)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_29)).elim) (fun r_1 => r_1))))
        have u_lm21_31 : ¬v103 := (c919.elim (fun hl => ((hl u_lm21_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_23)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm21_29)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm21_8 r_3)).elim))))))))
        have u_lm21_32 : ¬v135 := (c1148.elim id (fun r_0 => ((r_0 u_lm21_15)).elim))
        have u_lm21_33 : ¬v136 := (c1159.elim id (fun r_0 => ((r_0 u_lm21_15)).elim))
        have u_lm21_34 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm21_15)).elim))
        have u_lm21_35 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm21_15)).elim))
        have u_lm21_36 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm21_15)).elim))
        have u_lm21_37 : ¬v140 := (c1183.elim id (fun r_0 => ((u_lm21_8 r_0)).elim))
        have u_lm21_38 : v72 := (c1184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_32 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_33 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm21_34 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm21_35 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm21_36 hl)).elim) (fun r_5 => (u_lm21_37 r_5)))))))))))).elim))
        have u_lm21_39 : v58 := (c1210.elim (fun hl => ((hl h_lm21_2)).elim) (fun r_0 => r_0))
        have u_lm21_40 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 u_lm21_39)).elim))
        have u_lm21_41 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 u_lm21_39)).elim))
        have u_lm21_42 : v60 := (c1211.elim (fun hl => ((hl h_lm21_2)).elim) (fun r_0 => r_0))
        have u_lm21_43 : ¬v18 := (c178.elim (fun hl => ((hl u_lm21_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm21_7)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm21_42)).elim) (fun r_3 => (h_lm21_1 r_3)))).elim))))))
        have u_lm21_44 : v113 := (c1023.elim (fun hl => ((u_lm21_43 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm21_9 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_10 hl)).elim) (fun r_2 => r_2))))))
        have u_lm21_45 : v4 := (c1022.elim (fun hl => ((hl u_lm21_44)).elim) (fun r_0 => r_0))
        have u_lm21_46 : ¬v31 := (c68.elim (fun hl => ((hl u_lm21_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm21_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm21_45)).elim) (fun r_2 => r_2))))))
        have u_lm21_47 : v30 := (c3.elim id (fun r_0 => ((u_lm21_46 r_0)).elim))
        have u_lm21_48 : ¬v29 := (c442.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm21_47)).elim) (fun r_1 => (r_1 u_lm21_39)))).elim))
        have u_lm21_49 : ¬v130 := (c1112.elim id (fun r_0 => ((r_0 u_lm21_47)).elim))
        have u_lm21_50 : ¬v131 := (c1122.elim id (fun r_0 => ((r_0 u_lm21_47)).elim))
        have u_lm21_51 : ¬v132 := (c1130.elim id (fun r_0 => ((r_0 u_lm21_47)).elim))
        have u_lm21_52 : ¬v133 := (c1136.elim id (fun r_0 => ((r_0 u_lm21_47)).elim))
        have u_lm21_53 : ¬v134 := (c1138.elim id (fun r_0 => ((u_lm21_48 r_0)).elim))
        have u_lm21_54 : v59 := (c1141.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm21_49 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm21_50 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm21_51 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm21_52 hl)).elim) (fun r_4 => (u_lm21_53 r_4)))))))))).elim))
        exact (c1212.elim (fun hl => ((hl h_lm21_2)).elim) (fun r_0 => (r_0 u_lm21_54)))
  have lm22 : v16 ∨ ¬v145 := by
    by_cases hpos_0 : v16
    · exact Or.inl hpos_0
    · have h_lm22_0 : ¬v16 := hpos_0
      refine Or.inr ?_
      intro h_lm22_1
      have u_lm22_0 : ¬v114 := (c1025.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_1 : ¬v118 := (c1042.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_2 : ¬v125 := (c1078.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_3 : ¬v129 := (c1102.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_4 : v58 := (c1210.elim (fun hl => ((hl h_lm22_1)).elim) (fun r_0 => r_0))
      have u_lm22_5 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 u_lm22_4)).elim))
      have u_lm22_6 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 u_lm22_4)).elim))
      have u_lm22_7 : v60 := (c1211.elim (fun hl => ((hl h_lm22_1)).elim) (fun r_0 => r_0))
      have u_lm22_8 : ¬v59 := (c1212.elim (fun hl => ((hl h_lm22_1)).elim) (fun r_0 => r_0))
      have u_lm22_9 : ¬v103 := (c986.elim (fun hl => ((hl u_lm22_4)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_7)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm22_8 r_2)).elim))))))
      have u_lm22_10 : ¬v106 := (lm10.elim id (fun r_0 => ((h_lm22_0 r_0)).elim))
      have u_lm22_11 : v15 := (c994.elim id (fun r_0 => ((u_lm22_10 r_0)).elim))
      have u_lm22_12 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_13 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_14 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm22_13 hl)).elim) (fun r_2 => (u_lm22_1 r_2)))))).elim))
      have u_lm22_15 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_16 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_17 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_18 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_19 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_20 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm22_11)).elim))
      have u_lm22_21 : ¬v135 := (c1148.elim id (fun r_0 => ((r_0 u_lm22_14)).elim))
      have u_lm22_22 : ¬v136 := (c1159.elim id (fun r_0 => ((r_0 u_lm22_14)).elim))
      have u_lm22_23 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm22_14)).elim))
      have u_lm22_24 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm22_14)).elim))
      have u_lm22_25 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm22_14)).elim))
      have u_lm22_26 : ¬v130 := lm14
      have u_lm22_27 : ¬v131 := lm15
      have u_lm22_28 : ¬v132 := lm16
      have u_lm22_29 : ¬v133 := lm17
      have u_lm22_30 : v134 := (c1141.elim (fun hl => ((u_lm22_8 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm22_26 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm22_27 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm22_28 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm22_29 hl)).elim) (fun r_4 => r_4))))))))))
      have u_lm22_31 : v29 := (c1138.elim (fun hl => ((hl u_lm22_30)).elim) (fun r_0 => r_0))
      have u_lm22_32 : ¬v30 := (c442.elim (fun hl => ((hl u_lm22_31)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm22_4)).elim))))
      have u_lm22_33 : v31 := (c3.elim (fun hl => ((u_lm22_32 hl)).elim) (fun r_0 => r_0))
      have u_lm22_34 : ¬v144 := (lm20.elim id (fun r_0 => ((r_0 h_lm22_1)).elim))
      have u_lm22_35 : ¬v3 := (lm21.elim id (fun r_0 => ((r_0.elim (fun hl => ((h_lm22_0 hl)).elim) (fun r_1 => (r_1 h_lm22_1)))).elim))
      have u_lm22_36 : v4 := (c1.elim (fun hl => ((u_lm22_35 hl)).elim) (fun r_0 => r_0))
      have u_lm22_37 : ¬v108 := (c1000.elim id (fun r_0 => ((u_lm22_35 r_0)).elim))
      have u_lm22_38 : v107 := (c1001.elim (fun hl => ((h_lm22_0 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm22_37 r_1)).elim))))
      have u_lm22_39 : v1 := (c995.elim (fun hl => ((hl u_lm22_38)).elim) (fun r_0 => r_0))
      have u_lm22_40 : ¬v2 := (c44.elim (fun hl => ((hl u_lm22_39)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl u_lm22_36)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm22_31)).elim) (fun r_3 => (u_lm22_35 r_3)))))).elim))))
      have u_lm22_41 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm22_40 r_0)).elim))
      have u_lm22_42 : v14 := (c990.elim id (fun r_0 => ((u_lm22_41 r_0)).elim))
      have u_lm22_43 : ¬v40 := (c113.elim (fun hl => ((hl u_lm22_42)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_1 => r_1))))
      have u_lm22_44 : ¬v109 := (c1006.elim id (fun r_0 => ((r_0 u_lm22_36)).elim))
      have u_lm22_45 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm22_40 r_0)).elim))
      have u_lm22_46 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm22_44 hl)).elim) (fun r_1 => (u_lm22_45 r_1)))).elim))
      have u_lm22_47 : ¬v43 := (c123.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_46)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((h_lm22_0 r_2)).elim))))))
      have u_lm22_48 : ¬v56 := (c164.elim (fun hl => ((hl u_lm22_42)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm22_46)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((h_lm22_0 r_3)).elim))))))))
      have u_lm22_49 : v55 := (c5.elim id (fun r_0 => ((u_lm22_48 r_0)).elim))
      have u_lm22_50 : ¬v18 := (c178.elim (fun hl => ((hl u_lm22_11)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm22_46)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm22_7)).elim) (fun r_3 => (h_lm22_0 r_3)))).elim))))))
      exact (lm19.elim (fun hl => ((u_lm22_35 hl)).elim) (fun r_0 => (u_lm22_50 r_0)))
  have lm23 : v3 ∨ ¬v145 := by
    by_cases hpos_0 : v3
    · exact Or.inl hpos_0
    · have h_lm23_0 : ¬v3 := hpos_0
      refine Or.inr ?_
      intro h_lm23_1
      have u_lm23_0 : v4 := (c1.elim (fun hl => ((h_lm23_0 hl)).elim) (fun r_0 => r_0))
      have u_lm23_1 : ¬v106 := (c992.elim id (fun r_0 => ((h_lm23_0 r_0)).elim))
      have u_lm23_2 : v15 := (c994.elim id (fun r_0 => ((u_lm23_1 r_0)).elim))
      have u_lm23_3 : ¬v108 := (c1000.elim id (fun r_0 => ((h_lm23_0 r_0)).elim))
      have u_lm23_4 : ¬v109 := (c1006.elim id (fun r_0 => ((r_0 u_lm23_0)).elim))
      have u_lm23_5 : ¬v111 := (c1015.elim id (fun r_0 => ((r_0 u_lm23_0)).elim))
      have u_lm23_6 : ¬v112 := (c1020.elim id (fun r_0 => ((r_0 u_lm23_0)).elim))
      have u_lm23_7 : ¬v113 := (c1021.elim id (fun r_0 => ((h_lm23_0 r_0)).elim))
      have u_lm23_8 : v18 := (c1023.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm23_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_6 hl)).elim) (fun r_2 => (u_lm23_7 r_2)))))).elim))
      have u_lm23_9 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_10 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_11 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_12 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_13 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_14 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_15 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_16 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_17 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm23_2)).elim))
      have u_lm23_18 : ¬v128 := (c1101.elim id (fun r_0 => ((r_0 u_lm23_8)).elim))
      have u_lm23_19 : v58 := (c1210.elim (fun hl => ((hl h_lm23_1)).elim) (fun r_0 => r_0))
      have u_lm23_20 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 u_lm23_19)).elim))
      have u_lm23_21 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 u_lm23_19)).elim))
      have u_lm23_22 : v60 := (c1211.elim (fun hl => ((hl h_lm23_1)).elim) (fun r_0 => r_0))
      have u_lm23_23 : ¬v59 := (c1212.elim (fun hl => ((hl h_lm23_1)).elim) (fun r_0 => r_0))
      have u_lm23_24 : ¬v103 := (c986.elim (fun hl => ((hl u_lm23_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_22)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm23_23 r_2)).elim))))))
      have u_lm23_25 : ¬v130 := lm14
      have u_lm23_26 : ¬v131 := lm15
      have u_lm23_27 : ¬v132 := lm16
      have u_lm23_28 : ¬v133 := lm17
      have u_lm23_29 : v134 := (c1141.elim (fun hl => ((u_lm23_23 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_25 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_26 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm23_27 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm23_28 hl)).elim) (fun r_4 => r_4))))))))))
      have u_lm23_30 : v29 := (c1138.elim (fun hl => ((hl u_lm23_29)).elim) (fun r_0 => r_0))
      have u_lm23_31 : ¬v30 := (c442.elim (fun hl => ((hl u_lm23_30)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm23_19)).elim))))
      have u_lm23_32 : v31 := (c3.elim (fun hl => ((u_lm23_31 hl)).elim) (fun r_0 => r_0))
      have u_lm23_33 : ¬v144 := (lm20.elim id (fun r_0 => ((r_0 h_lm23_1)).elim))
      have u_lm23_34 : v16 := (lm22.elim id (fun r_0 => ((r_0 h_lm23_1)).elim))
      have u_lm23_35 : ¬v42 := (c122.elim (fun hl => ((hl u_lm23_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_34)).elim) (fun r_1 => r_1))))
      have u_lm23_36 : ¬v17 := (c175.elim (fun hl => ((hl u_lm23_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_34)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2 u_lm23_19)).elim))))))
      have u_lm23_37 : ¬v45 := (c130.elim (fun hl => ((hl u_lm23_34)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_8)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm23_36 r_2)).elim))))))
      have u_lm23_38 : v44 := (c4.elim id (fun r_0 => ((u_lm23_37 r_0)).elim))
      have u_lm23_39 : v110 := (c1010.elim (fun hl => ((u_lm23_36 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_4 hl)).elim) (fun r_1 => r_1))))
      have u_lm23_40 : v2 := (c1007.elim (fun hl => ((hl u_lm23_39)).elim) (fun r_0 => r_0))
      have u_lm23_41 : ¬v1 := (c44.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm23_40)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm23_0)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm23_30)).elim) (fun r_3 => (h_lm23_0 r_3)))))))).elim))
      have u_lm23_42 : ¬v105 := (c988.elim id (fun r_0 => ((u_lm23_41 r_0)).elim))
      have u_lm23_43 : v14 := (c990.elim id (fun r_0 => ((u_lm23_42 r_0)).elim))
      have u_lm23_44 : ¬v40 := (c113.elim (fun hl => ((hl u_lm23_43)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_2)).elim) (fun r_1 => r_1))))
      have u_lm23_45 : ¬v55 := (c163.elim (fun hl => ((hl u_lm23_43)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm23_34)).elim) (fun r_2 => r_2))))))
      have u_lm23_46 : v56 := (c5.elim (fun hl => ((u_lm23_45 hl)).elim) (fun r_0 => r_0))
      have u_lm23_47 : ¬v72 := (c304.elim (fun hl => ((hl u_lm23_43)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm23_34)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm23_8)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm23_36 r_4)).elim))))))))))
      have u_lm23_48 : ¬v28 := (c437.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm23_30)).elim) (fun r_1 => (r_1 u_lm23_46)))).elim))
      have u_lm23_49 : ¬v107 := (c995.elim id (fun r_0 => ((u_lm23_41 r_0)).elim))
      have u_lm23_50 : v115 := (c1030.elim (fun hl => ((u_lm23_44 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_9 hl)).elim) (fun r_1 => r_1))))
      have u_lm23_51 : v118 := (c1043.elim (fun hl => ((u_lm23_35 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_11 hl)).elim) (fun r_2 => r_2))))))
      have u_lm23_52 : ¬v121 := (c1057.elim id (fun r_0 => ((u_lm23_36 r_0)).elim))
      have u_lm23_53 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm23_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_13 hl)).elim) (fun r_2 => (u_lm23_52 r_2)))))).elim))
      have u_lm23_54 : ¬v74 := (c728.elim (fun hl => ((hl u_lm23_53)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm23_38)).elim) (fun r_1 => r_1))))
      have u_lm23_55 : ¬v124 := (c1076.elim id (fun r_0 => ((r_0 u_lm23_34)).elim))
      have u_lm23_56 : ¬v125 := (c1079.elim id (fun r_0 => ((u_lm23_36 r_0)).elim))
      have u_lm23_57 : v129 := (c1105.elim (fun hl => ((u_lm23_37 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_17 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm23_18 hl)).elim) (fun r_3 => r_3))))))))
      have u_lm23_58 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 u_lm23_53)).elim))
      have u_lm23_59 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 u_lm23_53)).elim))
      have u_lm23_60 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm23_53)).elim))
      have u_lm23_61 : ¬v138 := (c1172.elim id (fun r_0 => ((u_lm23_44 r_0)).elim))
      have u_lm23_62 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm23_53)).elim))
      have u_lm23_63 : ¬v140 := (c1182.elim id (fun r_0 => ((u_lm23_35 r_0)).elim))
      exact (c1184.elim (fun hl => ((u_lm23_47 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm23_58 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm23_59 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm23_60 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm23_61 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm23_62 hl)).elim) (fun r_5 => (u_lm23_63 r_5)))))))))))))
  have lm24 : ¬v143 := by
    intro h_lm24_0
    have u_lm24_0 : v54 := (c1201.elim (fun hl => ((hl h_lm24_0)).elim) (fun r_0 => r_0))
    have u_lm24_1 : ¬v141 := (c1188.elim id (fun r_0 => ((r_0 u_lm24_0)).elim))
    have u_lm24_2 : ¬v142 := (c1196.elim id (fun r_0 => ((r_0 u_lm24_0)).elim))
    have u_lm24_3 : v58 := (c1202.elim (fun hl => ((hl h_lm24_0)).elim) (fun r_0 => r_0))
    have u_lm24_4 : ¬v55 := (c1203.elim (fun hl => ((hl h_lm24_0)).elim) (fun r_0 => r_0))
    have u_lm24_5 : v56 := (c5.elim (fun hl => ((u_lm24_4 hl)).elim) (fun r_0 => r_0))
    exact (c1204.elim (fun hl => ((hl h_lm24_0)).elim) (fun r_0 => (r_0 u_lm24_5)))
  have lm25 : ¬v58 ∨ v97 ∨ v144 := by
    by_cases hpos_0 : ¬v58
    · exact Or.inl hpos_0
    · have h_lm25_0 : v58 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : v97
      · exact Or.inl hpos_1
      · have h_lm25_1 : ¬v97 := hpos_1
        refine Or.inr ?_
        by_contra h_lm25_2
        have u_lm25_0 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 h_lm25_0)).elim))
        have u_lm25_1 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 h_lm25_0)).elim))
        have u_lm25_2 : v143 := (c1209.elim (fun hl => ((h_lm25_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm25_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm25_1 hl)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((h_lm25_2 r_3)).elim))))))))
        exact (lm24 u_lm25_2)
  have lm26 : ¬v142 := by
    intro h_lm26_0
    have u_lm26_0 : v53 := (c1194.elim (fun hl => ((hl h_lm26_0)).elim) (fun r_0 => r_0))
    have u_lm26_1 : ¬v141 := (c1187.elim id (fun r_0 => ((r_0 u_lm26_0)).elim))
    have u_lm26_2 : v59 := (c1195.elim (fun hl => ((hl h_lm26_0)).elim) (fun r_0 => r_0))
    have u_lm26_3 : ¬v54 := (c1196.elim (fun hl => ((hl h_lm26_0)).elim) (fun r_0 => r_0))
    have u_lm26_4 : ¬v55 := (c1197.elim (fun hl => ((hl h_lm26_0)).elim) (fun r_0 => r_0))
    have u_lm26_5 : v56 := (c5.elim (fun hl => ((u_lm26_4 hl)).elim) (fun r_0 => r_0))
    exact (c1198.elim (fun hl => ((hl h_lm26_0)).elim) (fun r_0 => (r_0 u_lm26_5)))
  have lm27 : v97 ∨ v144 := by
    by_cases hpos_0 : v97
    · exact Or.inl hpos_0
    · have h_lm27_0 : ¬v97 := hpos_0
      refine Or.inr ?_
      by_contra h_lm27_1
      have u_lm27_0 : ¬v130 := lm14
      have u_lm27_1 : ¬v131 := lm15
      have u_lm27_2 : ¬v132 := lm16
      have u_lm27_3 : ¬v133 := lm17
      have u_lm27_4 : ¬v143 := lm24
      have u_lm27_5 : ¬v58 := (lm25.elim id (fun r_0 => ((r_0.elim (fun hl => ((h_lm27_0 hl)).elim) (fun r_1 => (h_lm27_1 r_1)))).elim))
      have u_lm27_6 : v59 := (c6.elim (fun hl => ((u_lm27_5 hl)).elim) (fun r_0 => r_0))
      have u_lm27_7 : ¬v141 := (c1193.elim id (fun r_0 => ((r_0 u_lm27_6)).elim))
      have u_lm27_8 : v142 := (c1209.elim (fun hl => ((h_lm27_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm27_7 hl)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((u_lm27_4 hl)).elim) (fun r_3 => (h_lm27_1 r_3)))).elim))))))
      exact (lm26 u_lm27_8)
  have lm28 : ¬v42 ∨ ¬v16 := by
    by_cases hpos_0 : ¬v42
    · exact Or.inl hpos_0
    · have h_lm28_0 : v42 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm28_1
      have u_lm28_0 : ¬v15 := (c122.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_1 => (r_1 h_lm28_0)))).elim))
      have u_lm28_1 : v14 := (c2.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_2 : ¬v41 := (c114.elim (fun hl => ((hl u_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm28_0 r_2)).elim))))))
      have u_lm28_3 : v106 := (c994.elim (fun hl => ((u_lm28_0 hl)).elim) (fun r_0 => r_0))
      have u_lm28_4 : v1 := (c991.elim (fun hl => ((hl u_lm28_3)).elim) (fun r_0 => r_0))
      have u_lm28_5 : ¬v2 := (c7.elim (fun hl => ((hl u_lm28_4)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm28_1)).elim))))
      have u_lm28_6 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm28_5 r_0)).elim))
      have u_lm28_7 : v3 := (c992.elim (fun hl => ((hl u_lm28_3)).elim) (fun r_0 => r_0))
      have u_lm28_8 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 u_lm28_7)).elim))
      have u_lm28_9 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm28_5 r_0)).elim))
      have u_lm28_10 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 u_lm28_7)).elim))
      have u_lm28_11 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm28_5 r_0)).elim))
      have u_lm28_12 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm28_10 hl)).elim) (fun r_1 => (u_lm28_11 r_1)))).elim))
      have u_lm28_13 : ¬v44 := (c129.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_12)).elim) (fun r_1 => r_1))))
      have u_lm28_14 : v45 := (c4.elim (fun hl => ((u_lm28_13 hl)).elim) (fun r_0 => r_0))
      have u_lm28_15 : ¬v111 := (c1014.elim id (fun r_0 => ((r_0 u_lm28_7)).elim))
      have u_lm28_16 : ¬v112 := (c1017.elim id (fun r_0 => ((u_lm28_5 r_0)).elim))
      have u_lm28_17 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm28_1)).elim))
      have u_lm28_18 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_19 : v40 := (c1030.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm28_17 hl)).elim) (fun r_1 => (u_lm28_18 r_1)))).elim))
      have u_lm28_20 : ¬v69 := (c708.elim (fun hl => ((hl u_lm28_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm28_2 r_2)).elim))))))
      have u_lm28_21 : ¬v116 := (c1033.elim id (fun r_0 => ((r_0 u_lm28_1)).elim))
      have u_lm28_22 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 h_lm28_1)).elim))
      have u_lm28_23 : ¬v118 := (c1041.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_24 : ¬v119 := (c1046.elim id (fun r_0 => ((r_0 u_lm28_1)).elim))
      have u_lm28_25 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 h_lm28_1)).elim))
      have u_lm28_26 : ¬v121 := (c1056.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_27 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm28_24 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm28_25 hl)).elim) (fun r_2 => (u_lm28_26 r_2)))))).elim))
      have u_lm28_28 : ¬v72 := (c722.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_27)).elim) (fun r_1 => r_1))))
      have u_lm28_29 : ¬v75 := (c729.elim (fun hl => ((hl u_lm28_27)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_14)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm28_13 r_2)).elim))))))
      have u_lm28_30 : ¬v97 := (c883.elim (fun hl => ((hl u_lm28_19)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm28_27)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm28_2 r_3)).elim))))))))
      have u_lm28_31 : ¬v102 := (c916.elim (fun hl => ((hl h_lm28_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm28_27)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm28_14)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm28_13 r_3)).elim))))))))
      have u_lm28_32 : ¬v122 := (c1062.elim id (fun r_0 => ((r_0 u_lm28_1)).elim))
      have u_lm28_33 : ¬v123 := (c1071.elim id (fun r_0 => ((r_0 h_lm28_1)).elim))
      have u_lm28_34 : ¬v124 := (c1074.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_35 : v125 := (c1080.elim (fun hl => ((u_lm28_13 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm28_32 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm28_33 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm28_34 hl)).elim) (fun r_3 => r_3))))))))
      have u_lm28_36 : ¬v126 := (c1083.elim id (fun r_0 => ((r_0 u_lm28_1)).elim))
      have u_lm28_37 : ¬v127 := (c1093.elim id (fun r_0 => ((r_0 h_lm28_1)).elim))
      have u_lm28_38 : ¬v128 := (c1097.elim id (fun r_0 => ((u_lm28_0 r_0)).elim))
      have u_lm28_39 : ¬v129 := (c1104.elim id (fun r_0 => ((r_0 u_lm28_12)).elim))
      have u_lm28_40 : ¬v135 := (c1146.elim id (fun r_0 => ((r_0 u_lm28_19)).elim))
      have u_lm28_41 : ¬v136 := (c1157.elim id (fun r_0 => ((r_0 u_lm28_19)).elim))
      have u_lm28_42 : ¬v137 := (c1166.elim id (fun r_0 => ((r_0 u_lm28_19)).elim))
      have u_lm28_43 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 h_lm28_0)).elim))
      have u_lm28_44 : ¬v139 := (c1178.elim id (fun r_0 => ((u_lm28_2 r_0)).elim))
      have u_lm28_45 : v140 := (c1184.elim (fun hl => ((u_lm28_28 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm28_40 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm28_41 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm28_42 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm28_43 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm28_44 hl)).elim) (fun r_5 => r_5))))))))))))
      have u_lm28_46 : ¬v57 := (lm6.elim (fun hl => ((hl h_lm28_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm28_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm28_12)).elim) (fun r_2 => r_2))))))
      have u_lm28_47 : ¬v144 := (c1207.elim id (fun r_0 => ((u_lm28_46 r_0)).elim))
      exact (lm27.elim (fun hl => ((u_lm28_30 hl)).elim) (fun r_0 => (u_lm28_47 r_0)))
  have lm29 : ¬v105 ∨ ¬v16 := by
    by_cases hpos_0 : ¬v105
    · exact Or.inl hpos_0
    · have h_lm29_0 : v105 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm29_1
      have u_lm29_0 : v1 := (c988.elim (fun hl => ((hl h_lm29_0)).elim) (fun r_0 => r_0))
      have u_lm29_1 : v2 := (c989.elim (fun hl => ((hl h_lm29_0)).elim) (fun r_0 => r_0))
      have u_lm29_2 : ¬v14 := (c7.elim (fun hl => ((hl u_lm29_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_1)).elim) (fun r_1 => r_1))))
      have u_lm29_3 : v15 := (c2.elim (fun hl => ((u_lm29_2 hl)).elim) (fun r_0 => r_0))
      have u_lm29_4 : ¬v3 := (c18.elim (fun hl => ((hl u_lm29_1)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 h_lm29_1)).elim))))
      have u_lm29_5 : v4 := (c1.elim (fun hl => ((u_lm29_4 hl)).elim) (fun r_0 => r_0))
      have u_lm29_6 : ¬v17 := (c19.elim (fun hl => ((hl u_lm29_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_5)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm29_4 r_2)).elim))))))
      have u_lm29_7 : ¬v29 := (c44.elim (fun hl => ((hl u_lm29_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm29_5)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm29_4 r_3)).elim))))))))
      have u_lm29_8 : ¬v42 := (c122.elim (fun hl => ((hl u_lm29_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm29_1)).elim) (fun r_1 => r_1))))
      have u_lm29_9 : ¬v106 := (c992.elim id (fun r_0 => ((u_lm29_4 r_0)).elim))
      have u_lm29_10 : ¬v107 := (c997.elim id (fun r_0 => ((r_0 u_lm29_1)).elim))
      have u_lm29_11 : ¬v108 := (c1000.elim id (fun r_0 => ((u_lm29_4 r_0)).elim))
      have u_lm29_12 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm29_1)).elim))
      have u_lm29_13 : v110 := (c1010.elim (fun hl => ((u_lm29_6 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm29_12 hl)).elim) (fun r_1 => r_1))))
      have u_lm29_14 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm29_1)).elim))
      have u_lm29_15 : ¬v112 := (c1020.elim id (fun r_0 => ((r_0 u_lm29_5)).elim))
      have u_lm29_16 : ¬v113 := (c1021.elim id (fun r_0 => ((u_lm29_4 r_0)).elim))
      have u_lm29_17 : v18 := (c1023.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm29_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_15 hl)).elim) (fun r_2 => (u_lm29_16 r_2)))))).elim))
      have u_lm29_18 : ¬v45 := (c130.elim (fun hl => ((hl h_lm29_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_17)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm29_6 r_2)).elim))))))
      have u_lm29_19 : v44 := (c4.elim id (fun r_0 => ((u_lm29_18 r_0)).elim))
      have u_lm29_20 : ¬v59 := (c176.elim (fun hl => ((hl u_lm29_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm29_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm29_17)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm29_6 r_3)).elim))))))))
      have u_lm29_21 : v58 := (c6.elim id (fun r_0 => ((u_lm29_20 r_0)).elim))
      have u_lm29_22 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm29_3)).elim))
      have u_lm29_23 : ¬v115 := (c1028.elim id (fun r_0 => ((u_lm29_2 r_0)).elim))
      have u_lm29_24 : v40 := (c1030.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm29_22 hl)).elim) (fun r_1 => (u_lm29_23 r_1)))).elim))
      have u_lm29_25 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm29_3)).elim))
      have u_lm29_26 : ¬v117 := (c1037.elim id (fun r_0 => ((u_lm29_2 r_0)).elim))
      have u_lm29_27 : v118 := (c1043.elim (fun hl => ((u_lm29_8 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm29_25 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_26 hl)).elim) (fun r_2 => r_2))))))
      have u_lm29_28 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm29_3)).elim))
      have u_lm29_29 : ¬v120 := (c1051.elim id (fun r_0 => ((u_lm29_2 r_0)).elim))
      have u_lm29_30 : ¬v121 := (c1057.elim id (fun r_0 => ((u_lm29_6 r_0)).elim))
      have u_lm29_31 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm29_28 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_29 hl)).elim) (fun r_2 => (u_lm29_30 r_2)))))).elim))
      have u_lm29_32 : ¬v74 := (c728.elim (fun hl => ((hl u_lm29_31)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm29_19)).elim) (fun r_1 => r_1))))
      have u_lm29_33 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm29_3)).elim))
      have u_lm29_34 : ¬v123 := (c1068.elim id (fun r_0 => ((u_lm29_2 r_0)).elim))
      have u_lm29_35 : ¬v124 := (c1076.elim id (fun r_0 => ((r_0 h_lm29_1)).elim))
      have u_lm29_36 : ¬v125 := (c1079.elim id (fun r_0 => ((u_lm29_6 r_0)).elim))
      have u_lm29_37 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm29_3)).elim))
      have u_lm29_38 : ¬v127 := (c1090.elim id (fun r_0 => ((u_lm29_2 r_0)).elim))
      have u_lm29_39 : ¬v128 := (c1099.elim id (fun r_0 => ((r_0 h_lm29_1)).elim))
      have u_lm29_40 : v129 := (c1105.elim (fun hl => ((u_lm29_18 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm29_37 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_38 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm29_39 hl)).elim) (fun r_3 => r_3))))))))
      have u_lm29_41 : ¬v134 := (c1138.elim id (fun r_0 => ((u_lm29_7 r_0)).elim))
      have u_lm29_42 : ¬v135 := (c1146.elim id (fun r_0 => ((r_0 u_lm29_24)).elim))
      have u_lm29_43 : ¬v136 := (c1157.elim id (fun r_0 => ((r_0 u_lm29_24)).elim))
      have u_lm29_44 : ¬v137 := (c1166.elim id (fun r_0 => ((r_0 u_lm29_24)).elim))
      have u_lm29_45 : ¬v138 := (c1173.elim id (fun r_0 => ((u_lm29_18 r_0)).elim))
      have u_lm29_46 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm29_31)).elim))
      have u_lm29_47 : ¬v140 := (c1182.elim id (fun r_0 => ((u_lm29_8 r_0)).elim))
      have u_lm29_48 : v72 := (c1184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm29_42 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_43 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm29_44 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm29_45 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm29_46 hl)).elim) (fun r_5 => (u_lm29_47 r_5)))))))))))).elim))
      have u_lm29_49 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 u_lm29_21)).elim))
      have u_lm29_50 : ¬v142 := (c1195.elim id (fun r_0 => ((u_lm29_20 r_0)).elim))
      have u_lm29_51 : ¬v130 := lm14
      have u_lm29_52 : ¬v131 := lm15
      have u_lm29_53 : ¬v132 := lm16
      have u_lm29_54 : v133 := (c1141.elim (fun hl => ((u_lm29_20 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm29_51 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm29_52 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm29_53 hl)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm29_41 r_4)).elim))))))))))
      exact (lm17 u_lm29_54)
  have lm30 : v17 ∨ ¬v72 ∨ ¬v14 ∨ ¬v15 ∨ ¬v16 := by
    by_cases hpos_0 : v17
    · exact Or.inl hpos_0
    · have h_lm30_0 : ¬v17 := hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v72
      · exact Or.inl hpos_1
      · have h_lm30_1 : v72 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v14
        · exact Or.inl hpos_2
        · have h_lm30_2 : v14 := not_not.mp hpos_2
          refine Or.inr ?_
          by_cases hpos_3 : ¬v15
          · exact Or.inl hpos_3
          · have h_lm30_3 : v15 := not_not.mp hpos_3
            refine Or.inr ?_
            intro h_lm30_4
            have u_lm30_0 : ¬v40 := (c113.elim (fun hl => ((hl h_lm30_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_1 => r_1))))
            have u_lm30_1 : ¬v42 := (c122.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm30_4)).elim) (fun r_1 => r_1))))
            have u_lm30_2 : ¬v55 := (c163.elim (fun hl => ((hl h_lm30_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm30_4)).elim) (fun r_2 => r_2))))))
            have u_lm30_3 : v56 := (c5.elim (fun hl => ((u_lm30_2 hl)).elim) (fun r_0 => r_0))
            have u_lm30_4 : ¬v18 := (c304.elim (fun hl => ((hl h_lm30_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm30_4)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((r_3.elim (fun hl => ((hl h_lm30_1)).elim) (fun r_4 => (h_lm30_0 r_4)))).elim))))))))
            have u_lm30_5 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 h_lm30_2)).elim))
            have u_lm30_6 : v115 := (c1030.elim (fun hl => ((u_lm30_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm30_5 hl)).elim) (fun r_1 => r_1))))
            have u_lm30_7 : ¬v116 := (c1032.elim id (fun r_0 => ((u_lm30_4 r_0)).elim))
            have u_lm30_8 : ¬v117 := (c1038.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
            have u_lm30_9 : v118 := (c1043.elim (fun hl => ((u_lm30_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm30_7 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_8 hl)).elim) (fun r_2 => r_2))))))
            have u_lm30_10 : ¬v119 := (c1046.elim id (fun r_0 => ((r_0 h_lm30_2)).elim))
            have u_lm30_11 : ¬v120 := (c1052.elim id (fun r_0 => ((u_lm30_4 r_0)).elim))
            have u_lm30_12 : ¬v121 := (c1057.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
            have u_lm30_13 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm30_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_11 hl)).elim) (fun r_2 => (u_lm30_12 r_2)))))).elim))
            have u_lm30_14 : ¬v122 := (c1062.elim id (fun r_0 => ((r_0 h_lm30_2)).elim))
            have u_lm30_15 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 h_lm30_3)).elim))
            have u_lm30_16 : ¬v124 := (c1075.elim id (fun r_0 => ((u_lm30_4 r_0)).elim))
            have u_lm30_17 : ¬v125 := (c1079.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
            have u_lm30_18 : v44 := (c1080.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm30_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_15 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm30_16 hl)).elim) (fun r_3 => (u_lm30_17 r_3)))))))).elim))
            have u_lm30_19 : ¬v74 := (c728.elim (fun hl => ((hl u_lm30_13)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm30_18)).elim) (fun r_1 => r_1))))
            have u_lm30_20 : ¬v126 := (c1083.elim id (fun r_0 => ((r_0 h_lm30_2)).elim))
            have u_lm30_21 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 h_lm30_3)).elim))
            have u_lm30_22 : ¬v128 := (c1099.elim id (fun r_0 => ((r_0 h_lm30_4)).elim))
            have u_lm30_23 : ¬v129 := (c1103.elim id (fun r_0 => ((u_lm30_4 r_0)).elim))
            have u_lm30_24 : v45 := (c1105.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm30_20 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_21 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm30_22 hl)).elim) (fun r_3 => (u_lm30_23 r_3)))))))).elim))
            have u_lm30_25 : ¬v76 := (c733.elim (fun hl => ((hl u_lm30_18)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm30_24)).elim) (fun r_1 => r_1))))
            have u_lm30_26 : ¬v104 := (c921.elim (fun hl => ((hl u_lm30_13)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm30_18)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm30_24)).elim) (fun r_2 => r_2))))))
            have u_lm30_27 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 u_lm30_13)).elim))
            have u_lm30_28 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 u_lm30_13)).elim))
            have u_lm30_29 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm30_13)).elim))
            have u_lm30_30 : ¬v138 := (c1172.elim id (fun r_0 => ((u_lm30_0 r_0)).elim))
            have u_lm30_31 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm30_13)).elim))
            have u_lm30_32 : ¬v140 := (c1182.elim id (fun r_0 => ((u_lm30_1 r_0)).elim))
            have u_lm30_33 : ¬v141 := (c1190.elim id (fun r_0 => ((r_0 u_lm30_3)).elim))
            have u_lm30_34 : ¬v142 := (c1198.elim id (fun r_0 => ((r_0 u_lm30_3)).elim))
            have u_lm30_35 : ¬v143 := (c1204.elim id (fun r_0 => ((r_0 u_lm30_3)).elim))
            have u_lm30_36 : ¬v144 := (c1206.elim id (fun r_0 => ((u_lm30_2 r_0)).elim))
            have u_lm30_37 : v97 := (c1209.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm30_33 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm30_34 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm30_35 hl)).elim) (fun r_3 => (u_lm30_36 r_3)))))))).elim))
            have u_lm30_38 : ¬v107 := (lm11.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
            have u_lm30_39 : ¬v108 := (lm12.elim id (fun r_0 => ((h_lm30_0 r_0)).elim))
            have u_lm30_40 : ¬v130 := lm14
            have u_lm30_41 : ¬v131 := lm15
            have u_lm30_42 : ¬v132 := lm16
            have u_lm30_43 : ¬v133 := lm17
            have u_lm30_44 : v3 := (lm19.elim id (fun r_0 => ((u_lm30_4 r_0)).elim))
            have u_lm30_45 : ¬v2 := (c18.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm30_44)).elim) (fun r_1 => (r_1 h_lm30_4)))).elim))
            have u_lm30_46 : v1 := (c0.elim id (fun r_0 => ((u_lm30_45 r_0)).elim))
            exact (c8.elim (fun hl => ((hl u_lm30_46)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm30_44)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm30_3)).elim) (fun r_2 => (u_lm30_45 r_2)))))))
  have lm31 : ¬v3 ∨ ¬v16 := by
    by_cases hpos_0 : ¬v3
    · exact Or.inl hpos_0
    · have h_lm31_0 : v3 := not_not.mp hpos_0
      refine Or.inr ?_
      intro h_lm31_1
      have u_lm31_0 : ¬v2 := (c18.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm31_0)).elim) (fun r_1 => (r_1 h_lm31_1)))).elim))
      have u_lm31_1 : v1 := (c0.elim id (fun r_0 => ((u_lm31_0 r_0)).elim))
      have u_lm31_2 : ¬v15 := (c8.elim (fun hl => ((hl u_lm31_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm31_0)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm31_0 r_2)).elim))))))
      have u_lm31_3 : v14 := (c2.elim id (fun r_0 => ((u_lm31_2 r_0)).elim))
      have u_lm31_4 : ¬v41 := (c114.elim (fun hl => ((hl u_lm31_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm31_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm31_2 r_2)).elim))))))
      have u_lm31_5 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm31_0 r_0)).elim))
      have u_lm31_6 : v106 := (c994.elim (fun hl => ((u_lm31_2 hl)).elim) (fun r_0 => r_0))
      have u_lm31_7 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 h_lm31_0)).elim))
      have u_lm31_8 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm31_0 r_0)).elim))
      have u_lm31_9 : ¬v109 := (c1005.elim id (fun r_0 => ((r_0 h_lm31_0)).elim))
      have u_lm31_10 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm31_0 r_0)).elim))
      have u_lm31_11 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm31_9 hl)).elim) (fun r_1 => (u_lm31_10 r_1)))).elim))
      have u_lm31_12 : ¬v44 := (c129.elim (fun hl => ((hl h_lm31_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm31_11)).elim) (fun r_1 => r_1))))
      have u_lm31_13 : v45 := (c4.elim (fun hl => ((u_lm31_12 hl)).elim) (fun r_0 => r_0))
      have u_lm31_14 : ¬v111 := (c1014.elim id (fun r_0 => ((r_0 h_lm31_0)).elim))
      have u_lm31_15 : ¬v112 := (c1017.elim id (fun r_0 => ((u_lm31_0 r_0)).elim))
      have u_lm31_16 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 u_lm31_3)).elim))
      have u_lm31_17 : ¬v115 := (c1029.elim id (fun r_0 => ((u_lm31_2 r_0)).elim))
      have u_lm31_18 : v40 := (c1030.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm31_16 hl)).elim) (fun r_1 => (u_lm31_17 r_1)))).elim))
      have u_lm31_19 : ¬v116 := (c1033.elim id (fun r_0 => ((r_0 u_lm31_3)).elim))
      have u_lm31_20 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 h_lm31_1)).elim))
      have u_lm31_21 : ¬v118 := (c1041.elim id (fun r_0 => ((u_lm31_2 r_0)).elim))
      have u_lm31_22 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm31_19 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm31_20 hl)).elim) (fun r_2 => (u_lm31_21 r_2)))))).elim))
      exact (lm28.elim (fun hl => ((hl u_lm31_22)).elim) (fun r_0 => (r_0 h_lm31_1)))
  have lm32 : ¬v72 ∨ ¬v16 ∨ ¬v14 ∨ ¬v15 := by
    by_cases hpos_0 : ¬v72
    · exact Or.inl hpos_0
    · have h_lm32_0 : v72 := not_not.mp hpos_0
      refine Or.inr ?_
      by_cases hpos_1 : ¬v16
      · exact Or.inl hpos_1
      · have h_lm32_1 : v16 := not_not.mp hpos_1
        refine Or.inr ?_
        by_cases hpos_2 : ¬v14
        · exact Or.inl hpos_2
        · have h_lm32_2 : v14 := not_not.mp hpos_2
          refine Or.inr ?_
          intro h_lm32_3
          have u_lm32_0 : ¬v40 := (c113.elim (fun hl => ((hl h_lm32_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_1 => r_1))))
          have u_lm32_1 : ¬v42 := (c122.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_1 => r_1))))
          have u_lm32_2 : ¬v55 := (c163.elim (fun hl => ((hl h_lm32_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_2 => r_2))))))
          have u_lm32_3 : v56 := (c5.elim (fun hl => ((u_lm32_2 hl)).elim) (fun r_0 => r_0))
          have u_lm32_4 : ¬v114 := (c1026.elim id (fun r_0 => ((r_0 h_lm32_2)).elim))
          have u_lm32_5 : v115 := (c1030.elim (fun hl => ((u_lm32_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm32_4 hl)).elim) (fun r_1 => r_1))))
          have u_lm32_6 : ¬v116 := (c1033.elim id (fun r_0 => ((r_0 h_lm32_2)).elim))
          have u_lm32_7 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 h_lm32_3)).elim))
          have u_lm32_8 : v118 := (c1043.elim (fun hl => ((u_lm32_1 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm32_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm32_7 hl)).elim) (fun r_2 => r_2))))))
          have u_lm32_9 : ¬v119 := (c1046.elim id (fun r_0 => ((r_0 h_lm32_2)).elim))
          have u_lm32_10 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 h_lm32_3)).elim))
          have u_lm32_11 : ¬v121 := (c1058.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
          have u_lm32_12 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm32_9 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm32_10 hl)).elim) (fun r_2 => (u_lm32_11 r_2)))))).elim))
          have u_lm32_13 : ¬v122 := (c1062.elim id (fun r_0 => ((r_0 h_lm32_2)).elim))
          have u_lm32_14 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 h_lm32_3)).elim))
          have u_lm32_15 : ¬v124 := (c1076.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
          have u_lm32_16 : ¬v126 := (c1083.elim id (fun r_0 => ((r_0 h_lm32_2)).elim))
          have u_lm32_17 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 h_lm32_3)).elim))
          have u_lm32_18 : ¬v128 := (c1099.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
          have u_lm32_19 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 u_lm32_12)).elim))
          have u_lm32_20 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 u_lm32_12)).elim))
          have u_lm32_21 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm32_12)).elim))
          have u_lm32_22 : ¬v138 := (c1172.elim id (fun r_0 => ((u_lm32_0 r_0)).elim))
          have u_lm32_23 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm32_12)).elim))
          have u_lm32_24 : ¬v140 := (c1182.elim id (fun r_0 => ((u_lm32_1 r_0)).elim))
          have u_lm32_25 : ¬v141 := (c1190.elim id (fun r_0 => ((r_0 u_lm32_3)).elim))
          have u_lm32_26 : ¬v142 := (c1198.elim id (fun r_0 => ((r_0 u_lm32_3)).elim))
          have u_lm32_27 : ¬v143 := (c1204.elim id (fun r_0 => ((r_0 u_lm32_3)).elim))
          have u_lm32_28 : ¬v144 := (c1206.elim id (fun r_0 => ((u_lm32_2 r_0)).elim))
          have u_lm32_29 : v97 := (c1209.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm32_25 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm32_26 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm32_27 hl)).elim) (fun r_3 => (u_lm32_28 r_3)))))))).elim))
          have u_lm32_30 : ¬v130 := lm14
          have u_lm32_31 : ¬v131 := lm15
          have u_lm32_32 : ¬v132 := lm16
          have u_lm32_33 : ¬v133 := lm17
          have u_lm32_34 : ¬v105 := (lm29.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
          have u_lm32_35 : v17 := (lm30.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl h_lm32_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm32_2)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_3 => (r_3 h_lm32_1)))))))).elim))
          have u_lm32_36 : ¬v44 := (c129.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_35)).elim) (fun r_1 => r_1))))
          have u_lm32_37 : v45 := (c4.elim (fun hl => ((u_lm32_36 hl)).elim) (fun r_0 => r_0))
          have u_lm32_38 : ¬v58 := (c175.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm32_35)).elim) (fun r_2 => r_2))))))
          have u_lm32_39 : v59 := (c6.elim (fun hl => ((u_lm32_38 hl)).elim) (fun r_0 => r_0))
          have u_lm32_40 : ¬v71 := (c303.elim (fun hl => ((hl h_lm32_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm32_3)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm32_35)).elim) (fun r_3 => r_3))))))))
          have u_lm32_41 : ¬v75 := (c729.elim (fun hl => ((hl u_lm32_12)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_37)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm32_36 r_2)).elim))))))
          have u_lm32_42 : v125 := (c1080.elim (fun hl => ((u_lm32_36 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm32_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm32_14 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm32_15 hl)).elim) (fun r_3 => r_3))))))))
          have u_lm32_43 : ¬v129 := (c1104.elim id (fun r_0 => ((r_0 u_lm32_35)).elim))
          have u_lm32_44 : ¬v145 := (c1210.elim id (fun r_0 => ((u_lm32_38 r_0)).elim))
          have u_lm32_45 : v103 := (c1213.elim id (fun r_0 => ((u_lm32_44 r_0)).elim))
          have u_lm32_46 : ¬v3 := (lm31.elim id (fun r_0 => ((r_0 h_lm32_1)).elim))
          have u_lm32_47 : v4 := (c1.elim (fun hl => ((u_lm32_46 hl)).elim) (fun r_0 => r_0))
          have u_lm32_48 : ¬v2 := (c19.elim id (fun r_0 => ((r_0.elim (fun hl => ((hl u_lm32_47)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm32_35)).elim) (fun r_2 => (u_lm32_46 r_2)))))).elim))
          have u_lm32_49 : v1 := (c0.elim id (fun r_0 => ((u_lm32_48 r_0)).elim))
          exact (c9.elim (fun hl => ((hl u_lm32_49)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm32_47)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl h_lm32_1)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm32_48 hl)).elim) (fun r_3 => (u_lm32_46 r_3)))))))))
  have lm33 : ¬v16 := by
    intro h_lm33_0
    have u_lm33_0 : ¬v116 := (c1035.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_1 : ¬v117 := (c1040.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_2 : ¬v119 := (c1048.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_3 : ¬v120 := (c1054.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_4 : ¬v121 := (c1058.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_5 : v43 := (c1059.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm33_3 hl)).elim) (fun r_2 => (u_lm33_4 r_2)))))).elim))
    have u_lm33_6 : ¬v122 := (c1064.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_7 : ¬v123 := (c1071.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_8 : ¬v124 := (c1076.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_9 : ¬v126 := (c1085.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_10 : ¬v127 := (c1093.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_11 : ¬v128 := (c1099.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_12 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 u_lm33_5)).elim))
    have u_lm33_13 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 u_lm33_5)).elim))
    have u_lm33_14 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 u_lm33_5)).elim))
    have u_lm33_15 : ¬v138 := (c1176.elim id (fun r_0 => ((r_0 u_lm33_5)).elim))
    have u_lm33_16 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 u_lm33_5)).elim))
    have u_lm33_17 : ¬v130 := lm14
    have u_lm33_18 : ¬v131 := lm15
    have u_lm33_19 : ¬v132 := lm16
    have u_lm33_20 : ¬v133 := lm17
    have u_lm33_21 : ¬v143 := lm24
    have u_lm33_22 : ¬v142 := lm26
    have u_lm33_23 : ¬v42 := (lm28.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_24 : v118 := (c1043.elim (fun hl => ((u_lm33_23 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm33_0 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm33_1 hl)).elim) (fun r_2 => r_2))))))
    have u_lm33_25 : v15 := (c1041.elim (fun hl => ((hl u_lm33_24)).elim) (fun r_0 => r_0))
    have u_lm33_26 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm33_25)).elim))
    have u_lm33_27 : ¬v140 := (c1182.elim id (fun r_0 => ((u_lm33_23 r_0)).elim))
    have u_lm33_28 : v72 := (c1184.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm33_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm33_13 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm33_14 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm33_15 hl)).elim) (fun r_4 => (r_4.elim (fun hl => ((u_lm33_16 hl)).elim) (fun r_5 => (u_lm33_27 r_5)))))))))))).elim))
    have u_lm33_29 : ¬v105 := (lm29.elim id (fun r_0 => ((r_0 h_lm33_0)).elim))
    have u_lm33_30 : v14 := (c990.elim id (fun r_0 => ((u_lm33_29 r_0)).elim))
    exact (lm32.elim (fun hl => ((hl u_lm33_28)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl h_lm33_0)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm33_30)).elim) (fun r_2 => (r_2 u_lm33_25)))))))
  have lm38 : ¬v106 := by
    intro h_lm38_0
    have u_lm38_0 : v1 := (c991.elim (fun hl => ((hl h_lm38_0)).elim) (fun r_0 => r_0))
    have u_lm38_1 : v3 := (c992.elim (fun hl => ((hl h_lm38_0)).elim) (fun r_0 => r_0))
    have u_lm38_2 : ¬v2 := (c993.elim (fun hl => ((hl h_lm38_0)).elim) (fun r_0 => r_0))
    have u_lm38_3 : ¬v15 := (c8.elim (fun hl => ((hl u_lm38_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm38_1)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm38_2 r_2)).elim))))))
    have u_lm38_4 : v14 := (c2.elim id (fun r_0 => ((u_lm38_3 r_0)).elim))
    have u_lm38_5 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm38_2 r_0)).elim))
    have u_lm38_6 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 u_lm38_1)).elim))
    have u_lm38_7 : ¬v108 := (c999.elim id (fun r_0 => ((u_lm38_2 r_0)).elim))
    have u_lm38_8 : v16 := (c1001.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm38_6 hl)).elim) (fun r_1 => (u_lm38_7 r_1)))).elim))
    exact (lm31.elim (fun hl => ((hl u_lm38_1)).elim) (fun r_0 => (r_0 u_lm38_8)))
  have lm39 : ¬v145 := by
    intro h_lm39_0
    have u_lm39_0 : v58 := (c1210.elim (fun hl => ((hl h_lm39_0)).elim) (fun r_0 => r_0))
    have u_lm39_1 : ¬v141 := (c1192.elim id (fun r_0 => ((r_0 u_lm39_0)).elim))
    have u_lm39_2 : ¬v142 := (c1200.elim id (fun r_0 => ((r_0 u_lm39_0)).elim))
    have u_lm39_3 : v60 := (c1211.elim (fun hl => ((hl h_lm39_0)).elim) (fun r_0 => r_0))
    have u_lm39_4 : ¬v59 := (c1212.elim (fun hl => ((hl h_lm39_0)).elim) (fun r_0 => r_0))
    have u_lm39_5 : ¬v103 := (c986.elim (fun hl => ((hl u_lm39_0)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm39_3)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm39_4 r_2)).elim))))))
    have u_lm39_6 : ¬v130 := lm14
    have u_lm39_7 : ¬v131 := lm15
    have u_lm39_8 : ¬v132 := lm16
    have u_lm39_9 : ¬v133 := lm17
    have u_lm39_10 : v134 := (c1141.elim (fun hl => ((u_lm39_4 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm39_6 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm39_7 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm39_8 hl)).elim) (fun r_3 => (r_3.elim (fun hl => ((u_lm39_9 hl)).elim) (fun r_4 => r_4))))))))))
    have u_lm39_11 : v29 := (c1138.elim (fun hl => ((hl u_lm39_10)).elim) (fun r_0 => r_0))
    have u_lm39_12 : ¬v30 := (c442.elim (fun hl => ((hl u_lm39_11)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1 u_lm39_0)).elim))))
    have u_lm39_13 : v31 := (c3.elim (fun hl => ((u_lm39_12 hl)).elim) (fun r_0 => r_0))
    have u_lm39_14 : ¬v144 := (lm20.elim id (fun r_0 => ((r_0 h_lm39_0)).elim))
    have u_lm39_15 : v16 := (lm22.elim id (fun r_0 => ((r_0 h_lm39_0)).elim))
    exact (lm33 u_lm39_15)
  have lm40 : v15 := by
    by_contra h_lm40_0
    have u_lm40_0 : v14 := (c2.elim id (fun r_0 => ((h_lm40_0 r_0)).elim))
    have u_lm40_1 : v106 := (c994.elim (fun hl => ((h_lm40_0 hl)).elim) (fun r_0 => r_0))
    exact (lm38 u_lm40_1)
  have lm50 : v42 := by
    by_contra h_lm50_0
    have u_lm50_0 : ¬v140 := (c1182.elim id (fun r_0 => ((h_lm50_0 r_0)).elim))
    have u_lm50_1 : ¬v130 := lm14
    have u_lm50_2 : ¬v131 := lm15
    have u_lm50_3 : ¬v132 := lm16
    have u_lm50_4 : ¬v133 := lm17
    have u_lm50_5 : ¬v143 := lm24
    have u_lm50_6 : ¬v142 := lm26
    have u_lm50_7 : ¬v16 := lm33
    have u_lm50_8 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_9 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_10 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_11 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_12 : ¬v106 := (lm10.elim id (fun r_0 => ((u_lm50_7 r_0)).elim))
    have u_lm50_13 : v15 := (c994.elim id (fun r_0 => ((u_lm50_12 r_0)).elim))
    have u_lm50_14 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm50_13)).elim))
    have u_lm50_15 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm50_13)).elim))
    exact (c1043.elim (fun hl => ((h_lm50_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm50_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm50_15 hl)).elim) (fun r_2 => (u_lm50_9 r_2)))))))
  have lm56 : v3 := by
    by_contra h_lm56_0
    have u_lm56_0 : v4 := (c1.elim (fun hl => ((h_lm56_0 hl)).elim) (fun r_0 => r_0))
    have u_lm56_1 : ¬v106 := (c992.elim id (fun r_0 => ((h_lm56_0 r_0)).elim))
    have u_lm56_2 : v15 := (c994.elim id (fun r_0 => ((u_lm56_1 r_0)).elim))
    have u_lm56_3 : ¬v108 := (c1000.elim id (fun r_0 => ((h_lm56_0 r_0)).elim))
    have u_lm56_4 : ¬v109 := (c1006.elim id (fun r_0 => ((r_0 u_lm56_0)).elim))
    have u_lm56_5 : ¬v111 := (c1015.elim id (fun r_0 => ((r_0 u_lm56_0)).elim))
    have u_lm56_6 : ¬v112 := (c1020.elim id (fun r_0 => ((r_0 u_lm56_0)).elim))
    have u_lm56_7 : ¬v113 := (c1021.elim id (fun r_0 => ((h_lm56_0 r_0)).elim))
    have u_lm56_8 : v18 := (c1023.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm56_5 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm56_6 hl)).elim) (fun r_2 => (u_lm56_7 r_2)))))).elim))
    have u_lm56_9 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_10 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_11 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_12 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_13 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_14 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_15 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_16 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_17 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm56_2)).elim))
    have u_lm56_18 : ¬v128 := (c1101.elim id (fun r_0 => ((r_0 u_lm56_8)).elim))
    have u_lm56_19 : ¬v130 := lm14
    have u_lm56_20 : ¬v131 := lm15
    have u_lm56_21 : ¬v132 := lm16
    have u_lm56_22 : ¬v133 := lm17
    have u_lm56_23 : ¬v145 := (lm23.elim (fun hl => ((h_lm56_0 hl)).elim) (fun r_0 => r_0))
    have u_lm56_24 : v103 := (c1213.elim id (fun r_0 => ((u_lm56_23 r_0)).elim))
    have u_lm56_25 : ¬v143 := lm24
    have u_lm56_26 : ¬v142 := lm26
    have u_lm56_27 : ¬v16 := lm33
    have u_lm56_28 : v107 := (c1001.elim (fun hl => ((u_lm56_27 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((u_lm56_3 r_1)).elim))))
    have u_lm56_29 : v1 := (c995.elim (fun hl => ((hl u_lm56_28)).elim) (fun r_0 => r_0))
    have u_lm56_30 : ¬v2 := (c997.elim (fun hl => ((hl u_lm56_28)).elim) (fun r_0 => r_0))
    have u_lm56_31 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm56_30 r_0)).elim))
    have u_lm56_32 : v14 := (c990.elim id (fun r_0 => ((u_lm56_31 r_0)).elim))
    have u_lm56_33 : ¬v40 := (c113.elim (fun hl => ((hl u_lm56_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_2)).elim) (fun r_1 => r_1))))
    have u_lm56_34 : ¬v110 := (c1007.elim id (fun r_0 => ((u_lm56_30 r_0)).elim))
    have u_lm56_35 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm56_4 hl)).elim) (fun r_1 => (u_lm56_34 r_1)))).elim))
    have u_lm56_36 : ¬v43 := (c123.elim (fun hl => ((hl u_lm56_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_35)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm56_27 r_2)).elim))))))
    have u_lm56_37 : ¬v46 := (c134.elim (fun hl => ((hl u_lm56_35)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_8)).elim) (fun r_1 => r_1))))
    have u_lm56_38 : ¬v56 := (c164.elim (fun hl => ((hl u_lm56_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm56_35)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm56_27 r_3)).elim))))))))
    have u_lm56_39 : v55 := (c5.elim id (fun r_0 => ((u_lm56_38 r_0)).elim))
    have u_lm56_40 : ¬v60 := (c178.elim (fun hl => ((hl u_lm56_2)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_35)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm56_8)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm56_27 r_3)).elim))))))))
    have u_lm56_41 : ¬v73 := (c311.elim (fun hl => ((hl u_lm56_32)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_2)).elim) (fun r_1 => (r_1.elim (fun hl => ((hl u_lm56_35)).elim) (fun r_2 => (r_2.elim (fun hl => ((hl u_lm56_8)).elim) (fun r_3 => (r_3.elim id (fun r_4 => ((u_lm56_27 r_4)).elim))))))))))
    have u_lm56_42 : v115 := (c1030.elim (fun hl => ((u_lm56_33 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm56_9 hl)).elim) (fun r_1 => r_1))))
    have u_lm56_43 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm56_27 r_0)).elim))
    have u_lm56_44 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm56_10 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm56_11 hl)).elim) (fun r_2 => (u_lm56_43 r_2)))))).elim))
    have u_lm56_45 : v121 := (c1059.elim (fun hl => ((u_lm56_36 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm56_12 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm56_13 hl)).elim) (fun r_2 => r_2))))))
    have u_lm56_46 : ¬v124 := (c1077.elim id (fun r_0 => ((r_0 u_lm56_35)).elim))
    have u_lm56_47 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm56_27 r_0)).elim))
    have u_lm56_48 : v44 := (c1080.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm56_14 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm56_15 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm56_46 hl)).elim) (fun r_3 => (u_lm56_47 r_3)))))))).elim))
    have u_lm56_49 : ¬v45 := (c919.elim (fun hl => ((hl u_lm56_44)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm56_48)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm56_24)).elim) (fun r_3 => (u_lm56_36 r_3)))).elim))))))
    have u_lm56_50 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm56_27 r_0)).elim))
    exact (c1105.elim (fun hl => ((u_lm56_49 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm56_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm56_17 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm56_18 hl)).elim) (fun r_3 => (u_lm56_50 r_3)))))))))
  have lm57 : ¬v107 := by
    intro h_lm57_0
    have u_lm57_0 : v1 := (c995.elim (fun hl => ((hl h_lm57_0)).elim) (fun r_0 => r_0))
    have u_lm57_1 : v4 := (c996.elim (fun hl => ((hl h_lm57_0)).elim) (fun r_0 => r_0))
    have u_lm57_2 : ¬v2 := (c997.elim (fun hl => ((hl h_lm57_0)).elim) (fun r_0 => r_0))
    have u_lm57_3 : ¬v105 := (c989.elim id (fun r_0 => ((u_lm57_2 r_0)).elim))
    have u_lm57_4 : v14 := (c990.elim id (fun r_0 => ((u_lm57_3 r_0)).elim))
    have u_lm57_5 : ¬v3 := (c998.elim (fun hl => ((hl h_lm57_0)).elim) (fun r_0 => r_0))
    exact (u_lm57_5 lm56)
  have lm62 : v108 := by
    by_contra h_lm62_0
    have u_lm62_0 : ¬v130 := lm14
    have u_lm62_1 : ¬v131 := lm15
    have u_lm62_2 : ¬v132 := lm16
    have u_lm62_3 : ¬v133 := lm17
    have u_lm62_4 : ¬v143 := lm24
    have u_lm62_5 : ¬v142 := lm26
    have u_lm62_6 : ¬v16 := lm33
    have u_lm62_7 : v107 := (c1001.elim (fun hl => ((u_lm62_6 hl)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((h_lm62_0 r_1)).elim))))
    exact (lm57 u_lm62_7)
  have lm63 : v17 := by
    by_contra h_lm63_0
    have u_lm63_0 : ¬v117 := (c1038.elim id (fun r_0 => ((h_lm63_0 r_0)).elim))
    have u_lm63_1 : ¬v121 := (c1057.elim id (fun r_0 => ((h_lm63_0 r_0)).elim))
    have u_lm63_2 : ¬v125 := (c1079.elim id (fun r_0 => ((h_lm63_0 r_0)).elim))
    have u_lm63_3 : ¬v107 := (lm11.elim id (fun r_0 => ((h_lm63_0 r_0)).elim))
    have u_lm63_4 : ¬v108 := (lm12.elim id (fun r_0 => ((h_lm63_0 r_0)).elim))
    exact (u_lm63_4 lm62)
  have lm65 : ¬v124 := by
    intro h_lm65_0
    have u_lm65_0 : v15 := (c1074.elim (fun hl => ((hl h_lm65_0)).elim) (fun r_0 => r_0))
    have u_lm65_1 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_2 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_3 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_4 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_5 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_6 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_7 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm65_0)).elim))
    have u_lm65_8 : v18 := (c1075.elim (fun hl => ((hl h_lm65_0)).elim) (fun r_0 => r_0))
    have u_lm65_9 : ¬v16 := (c1076.elim (fun hl => ((hl h_lm65_0)).elim) (fun r_0 => r_0))
    have u_lm65_10 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm65_9 r_0)).elim))
    have u_lm65_11 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm65_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm65_3 hl)).elim) (fun r_2 => (u_lm65_10 r_2)))))).elim))
    have u_lm65_12 : ¬v17 := (c1077.elim (fun hl => ((hl h_lm65_0)).elim) (fun r_0 => r_0))
    exact (u_lm65_12 lm63)
  have lm66 : ¬v128 := by
    intro h_lm66_0
    have u_lm66_0 : v15 := (c1097.elim (fun hl => ((hl h_lm66_0)).elim) (fun r_0 => r_0))
    have u_lm66_1 : ¬v114 := (c1027.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_2 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_3 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_4 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_5 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_6 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_7 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_8 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_9 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm66_0)).elim))
    have u_lm66_10 : v19 := (c1098.elim (fun hl => ((hl h_lm66_0)).elim) (fun r_0 => r_0))
    have u_lm66_11 : ¬v16 := (c1099.elim (fun hl => ((hl h_lm66_0)).elim) (fun r_0 => r_0))
    have u_lm66_12 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm66_11 r_0)).elim))
    have u_lm66_13 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm66_2 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm66_3 hl)).elim) (fun r_2 => (u_lm66_12 r_2)))))).elim))
    have u_lm66_14 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm66_11 r_0)).elim))
    have u_lm66_15 : ¬v17 := (c1100.elim (fun hl => ((hl h_lm66_0)).elim) (fun r_0 => r_0))
    exact (u_lm66_15 lm63)
  have lm67 : ¬v43 := by
    intro h_lm67_0
    have u_lm67_0 : ¬v135 := (c1149.elim id (fun r_0 => ((r_0 h_lm67_0)).elim))
    have u_lm67_1 : ¬v136 := (c1160.elim id (fun r_0 => ((r_0 h_lm67_0)).elim))
    have u_lm67_2 : ¬v137 := (c1169.elim id (fun r_0 => ((r_0 h_lm67_0)).elim))
    have u_lm67_3 : ¬v138 := (c1176.elim id (fun r_0 => ((r_0 h_lm67_0)).elim))
    have u_lm67_4 : ¬v139 := (c1181.elim id (fun r_0 => ((r_0 h_lm67_0)).elim))
    have u_lm67_5 : ¬v130 := lm14
    have u_lm67_6 : ¬v131 := lm15
    have u_lm67_7 : ¬v132 := lm16
    have u_lm67_8 : ¬v133 := lm17
    have u_lm67_9 : ¬v143 := lm24
    have u_lm67_10 : ¬v142 := lm26
    have u_lm67_11 : ¬v16 := lm33
    have u_lm67_12 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm67_11 r_0)).elim))
    have u_lm67_13 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm67_11 r_0)).elim))
    have u_lm67_14 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm67_11 r_0)).elim))
    have u_lm67_15 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm67_11 r_0)).elim))
    have u_lm67_16 : ¬v106 := (lm10.elim id (fun r_0 => ((u_lm67_11 r_0)).elim))
    have u_lm67_17 : v15 := (c994.elim id (fun r_0 => ((u_lm67_16 r_0)).elim))
    have u_lm67_18 : ¬v17 := (c123.elim (fun hl => ((hl u_lm67_17)).elim) (fun r_0 => (r_0.elim id (fun r_1 => ((r_1.elim (fun hl => ((hl h_lm67_0)).elim) (fun r_2 => (u_lm67_11 r_2)))).elim))))
    exact (u_lm67_18 lm63)
  have lm69 : v45 := by
    by_contra h_lm69_0
    have u_lm69_0 : v44 := (c4.elim id (fun r_0 => ((h_lm69_0 r_0)).elim))
    have u_lm69_1 : ¬v135 := (c1150.elim id (fun r_0 => ((r_0 u_lm69_0)).elim))
    have u_lm69_2 : ¬v136 := (c1161.elim id (fun r_0 => ((r_0 u_lm69_0)).elim))
    have u_lm69_3 : ¬v137 := (c1170.elim id (fun r_0 => ((r_0 u_lm69_0)).elim))
    have u_lm69_4 : ¬v138 := (c1173.elim id (fun r_0 => ((h_lm69_0 r_0)).elim))
    have u_lm69_5 : ¬v130 := lm14
    have u_lm69_6 : ¬v131 := lm15
    have u_lm69_7 : ¬v132 := lm16
    have u_lm69_8 : ¬v133 := lm17
    have u_lm69_9 : ¬v143 := lm24
    have u_lm69_10 : ¬v142 := lm26
    have u_lm69_11 : ¬v16 := lm33
    have u_lm69_12 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm69_11 r_0)).elim))
    have u_lm69_13 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm69_11 r_0)).elim))
    have u_lm69_14 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm69_11 r_0)).elim))
    have u_lm69_15 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm69_11 r_0)).elim))
    have u_lm69_16 : ¬v106 := (lm10.elim id (fun r_0 => ((u_lm69_11 r_0)).elim))
    have u_lm69_17 : v15 := (c994.elim id (fun r_0 => ((u_lm69_16 r_0)).elim))
    have u_lm69_18 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_19 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_20 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm69_18 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm69_19 hl)).elim) (fun r_2 => (u_lm69_13 r_2)))))).elim))
    have u_lm69_21 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_22 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_23 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_24 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_25 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_26 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm69_17)).elim))
    have u_lm69_27 : v128 := (c1105.elim (fun hl => ((h_lm69_0 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm69_25 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm69_26 hl)).elim) (fun r_2 => (r_2.elim id (fun r_3 => ((u_lm69_15 r_3)).elim))))))))
    exact (lm66 u_lm69_27)
  have lm72 : False := by
    have u_lm72_0 : ¬v130 := lm14
    have u_lm72_1 : ¬v131 := lm15
    have u_lm72_2 : ¬v132 := lm16
    have u_lm72_3 : ¬v133 := lm17
    have u_lm72_4 : ¬v143 := lm24
    have u_lm72_5 : ¬v142 := lm26
    have u_lm72_6 : ¬v16 := lm33
    have u_lm72_7 : ¬v114 := (c1025.elim id (fun r_0 => ((u_lm72_6 r_0)).elim))
    have u_lm72_8 : ¬v118 := (c1042.elim id (fun r_0 => ((u_lm72_6 r_0)).elim))
    have u_lm72_9 : ¬v125 := (c1078.elim id (fun r_0 => ((u_lm72_6 r_0)).elim))
    have u_lm72_10 : ¬v129 := (c1102.elim id (fun r_0 => ((u_lm72_6 r_0)).elim))
    have u_lm72_11 : ¬v106 := (lm10.elim id (fun r_0 => ((u_lm72_6 r_0)).elim))
    have u_lm72_12 : v15 := (c994.elim id (fun r_0 => ((u_lm72_11 r_0)).elim))
    have u_lm72_13 : ¬v116 := (c1034.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_14 : ¬v117 := (c1039.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_15 : v42 := (c1043.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm72_13 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm72_14 hl)).elim) (fun r_2 => (u_lm72_8 r_2)))))).elim))
    have u_lm72_16 : ¬v119 := (c1047.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_17 : ¬v120 := (c1053.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_18 : ¬v122 := (c1063.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_19 : ¬v123 := (c1070.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_20 : ¬v126 := (c1084.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_21 : ¬v127 := (c1092.elim id (fun r_0 => ((r_0 u_lm72_12)).elim))
    have u_lm72_22 : ¬v135 := (c1148.elim id (fun r_0 => ((r_0 u_lm72_15)).elim))
    have u_lm72_23 : ¬v136 := (c1159.elim id (fun r_0 => ((r_0 u_lm72_15)).elim))
    have u_lm72_24 : ¬v137 := (c1168.elim id (fun r_0 => ((r_0 u_lm72_15)).elim))
    have u_lm72_25 : ¬v138 := (c1175.elim id (fun r_0 => ((r_0 u_lm72_15)).elim))
    have u_lm72_26 : ¬v139 := (c1180.elim id (fun r_0 => ((r_0 u_lm72_15)).elim))
    have u_lm72_27 : ¬v145 := (lm22.elim (fun hl => ((u_lm72_6 hl)).elim) (fun r_0 => r_0))
    have u_lm72_28 : v103 := (c1213.elim id (fun r_0 => ((u_lm72_27 r_0)).elim))
    have u_lm72_29 : v3 := lm56
    have u_lm72_30 : ¬v107 := (c998.elim id (fun r_0 => ((r_0 u_lm72_29)).elim))
    have u_lm72_31 : v108 := (c1001.elim (fun hl => ((u_lm72_6 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm72_30 hl)).elim) (fun r_1 => r_1))))
    have u_lm72_32 : v2 := (c999.elim (fun hl => ((hl u_lm72_31)).elim) (fun r_0 => r_0))
    have u_lm72_33 : ¬v109 := (c1004.elim id (fun r_0 => ((r_0 u_lm72_32)).elim))
    have u_lm72_34 : ¬v110 := (c1009.elim id (fun r_0 => ((r_0 u_lm72_29)).elim))
    have u_lm72_35 : v17 := (c1010.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm72_33 hl)).elim) (fun r_1 => (u_lm72_34 r_1)))).elim))
    have u_lm72_36 : ¬v43 := (c123.elim (fun hl => ((hl u_lm72_12)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm72_35)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm72_6 r_2)).elim))))))
    have u_lm72_37 : ¬v111 := (c1013.elim id (fun r_0 => ((r_0 u_lm72_32)).elim))
    have u_lm72_38 : ¬v112 := (c1019.elim id (fun r_0 => ((r_0 u_lm72_29)).elim))
    have u_lm72_39 : v121 := (c1059.elim (fun hl => ((u_lm72_36 hl)).elim) (fun r_0 => (r_0.elim (fun hl => ((u_lm72_16 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm72_17 hl)).elim) (fun r_2 => r_2))))))
    have u_lm72_40 : ¬v124 := (c1077.elim id (fun r_0 => ((r_0 u_lm72_35)).elim))
    have u_lm72_41 : v44 := (c1080.elim id (fun r_0 => ((r_0.elim (fun hl => ((u_lm72_18 hl)).elim) (fun r_1 => (r_1.elim (fun hl => ((u_lm72_19 hl)).elim) (fun r_2 => (r_2.elim (fun hl => ((u_lm72_40 hl)).elim) (fun r_3 => (u_lm72_9 r_3)))))))).elim))
    have u_lm72_42 : ¬v73 := (c723.elim (fun hl => ((hl u_lm72_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm72_41)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((u_lm72_36 r_2)).elim))))))
    have u_lm72_43 : ¬v45 := (c919.elim (fun hl => ((hl u_lm72_15)).elim) (fun r_0 => (r_0.elim (fun hl => ((hl u_lm72_41)).elim) (fun r_1 => (r_1.elim id (fun r_2 => ((r_2.elim (fun hl => ((hl u_lm72_28)).elim) (fun r_3 => (u_lm72_36 r_3)))).elim))))))
    exact (u_lm72_43 lm69)
  exact lm72

private lemma c3_70_c7 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c8 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c9 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c18 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c19 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c27 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(1 * q + 2 ∈ Set.range a) ∨ ¬(1 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_70_c43 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c44 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c68 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c113 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c114 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c115 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c116 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg15 : x = 2 * q + 2
      · subst hg15; exact hl_3 hxA
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact hl_4 hxA
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact hl_5 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_70_c122 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c123 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c124 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c129 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c130 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c134 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c163 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c164 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c165 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 5 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ (2 * q + 3 ∈ Set.range a) ∨ (2 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4, hl_5⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg16 : x = 2 * q + 3
      · subst hg16; exact (hl_4 hxA).elim
      by_cases hg17 : x = 2 * q + 4
      · subst hg17; exact (hl_5 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_70_c169 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c175 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c176 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c178 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c303 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(2 * q + 1 ∈ Set.range a) ∨ ¬(2 * q + 2 ∈ Set.range a) ∨ ¬(2 * q + 3 ∈ Set.range a) ∨ ¬(2 * q + 4 ∈ Set.range a) ∨ ¬(8 * q + 10 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec4 hpos hmono hsocf hl_0 hl_1 hl_2 hl_3 (by omega) (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_4 using 1; ring)

private lemma c3_70_c304 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c311 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c437 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(3 * q + 3 ∈ Set.range a) ∨ ¬(3 * q + 4 ∈ Set.range a) ∨ ¬(6 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_70_c442 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c708 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(8 * q + 8 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg41 : x = 4 * q + 4
      · subst hg41; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_70_c722 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c723 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c728 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c729 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c733 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c883 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 3 ∈ Set.range a) ∨ ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(12 * q + 14 ∈ Set.range a) ∨ (4 * q + 4 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg41 : x = 4 * q + 4
      · subst hg41; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_70_c916 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 5 ∈ Set.range a) ∨ ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 19 ∈ Set.range a) ∨ (4 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3, hl_4⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg44 : x = 4 * q + 7
      · subst hg44; exact (hl_4 hxA).elim
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_70_c919 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c921 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(4 * q + 6 ∈ Set.range a) ∨ ¬(4 * q + 7 ∈ Set.range a) ∨ ¬(4 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 21 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec3 hpos hmono hsocf hl_0 hl_1 hl_2 (by omega) (by omega)
    (fun x hx1 hx2 hxA => by
      omega)
  exact hsum (by convert hl_3 using 1; ring)

private lemma c3_70_c974 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
    (hsocf : Erdos839V2.SumOfConsecutiveFree a) (q : ℕ) :
    ¬(6 * q + 6 ∈ Set.range a) ∨ ¬(6 * q + 8 ∈ Set.range a) ∨ ¬(12 * q + 14 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a) := by
  classical
  by_contra hbad
  push_neg at hbad
  rcases hbad with ⟨hl_0, hl_1, hl_2, hl_3⟩
  have hsum := Erdos839LogUB64_99.not_mem_of_consec2 hpos hmono hsocf hl_0 hl_1 (by omega)
    (fun x hx1 hx2 hxA => by
      by_cases hg56 : x = 6 * q + 7
      · subst hg56; exact hl_3 hxA
      omega)
  exact hsum (by convert hl_2 using 1; ring)

private lemma c3_70_c982 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_c986 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a)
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

private lemma c3_70_f990 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f994 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1001 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1010 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1023 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1030 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 3 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 3 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 2 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 3 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 3) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair114 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 3 := by omega
      exact ⟨hpair114 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega)⟩
    · right
      have hu_eq : u = 2 * q + 1 := by omega
      have hv_eq : v = 2 * q + 2 := by omega
      exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_70_f1043 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1059 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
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

private lemma c3_70_f1080 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 7 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 7 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) ∨ ((2 * q + 3 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 7 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 7) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair122 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 7 := by omega
      exact ⟨hpair122 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega)⟩
    · right
      by_cases hpair123 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 6 := by omega
        exact ⟨hpair123 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
      · right
        by_cases hpair124 : u = 2 * q + 2
        · left
          have hv_eq : v = 2 * q + 5 := by omega
          exact ⟨hpair124 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 2 * q + 3 := by omega
          have hv_eq : v = 2 * q + 4 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_70_f1105 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 4 * q + 8 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) (hrb : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a)) :
    (4 * q + 8 ∈ Set.range a) ∨ ((2 * q + 0 ∈ Set.range a) ∧ (2 * q + 8 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 7 ∈ Set.range a)) ∨ ((2 * q + 1 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)) ∨ ((2 * q + 2 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)) ∨ ((2 * q + 3 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)) := by
  by_cases htgt : (4 * q + 8 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 4 * q + 8) (lo := 2 * q + 0) (hi := 2 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨2 * q + 1, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨2 * q + 1, by omega, by omega, hrb⟩)
    by_cases hpair126 : u = 2 * q + 0
    · left
      have hv_eq : v = 2 * q + 8 := by omega
      exact ⟨hpair126 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 1) (by omega) (by omega), hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega), hgap (2 * q + 7) (by omega) (by omega)⟩
    · right
      by_cases hpair127 : u = 2 * q + 1
      · left
        have hv_eq : v = 2 * q + 7 := by omega
        exact ⟨hpair127 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 2) (by omega) (by omega), hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega), hgap (2 * q + 6) (by omega) (by omega)⟩
      · right
        by_cases hpair128 : u = 2 * q + 2
        · left
          have hv_eq : v = 2 * q + 6 := by omega
          exact ⟨hpair128 ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 3) (by omega) (by omega), hgap (2 * q + 4) (by omega) (by omega), hgap (2 * q + 5) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 2 * q + 3 := by omega
          have hv_eq : v = 2 * q + 5 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (2 * q + 4) (by omega) (by omega)⟩

private lemma c3_70_f1141 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 6 * q + 10 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (3 * q + 5 ∈ Set.range a) ∨ (3 * q + 6 ∈ Set.range a)) (hrb : (3 * q + 5 ∈ Set.range a) ∨ (3 * q + 6 ∈ Set.range a)) :
    (6 * q + 10 ∈ Set.range a) ∨ ((3 * q + 0 ∈ Set.range a) ∧ (3 * q + 10 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 9 ∈ Set.range a)) ∨ ((3 * q + 1 ∈ Set.range a) ∧ (3 * q + 9 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a)) ∨ ((3 * q + 2 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)) ∨ ((3 * q + 3 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)) ∨ ((3 * q + 4 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)) := by
  by_cases htgt : (6 * q + 10 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 6 * q + 10) (lo := 3 * q + 0) (hi := 3 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨3 * q + 5, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨3 * q + 5, by omega, by omega, hrb⟩)
    by_cases hpair130 : u = 3 * q + 0
    · left
      have hv_eq : v = 3 * q + 10 := by omega
      exact ⟨hpair130 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 1) (by omega) (by omega), hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega), hgap (3 * q + 9) (by omega) (by omega)⟩
    · right
      by_cases hpair131 : u = 3 * q + 1
      · left
        have hv_eq : v = 3 * q + 9 := by omega
        exact ⟨hpair131 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 2) (by omega) (by omega), hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega), hgap (3 * q + 8) (by omega) (by omega)⟩
      · right
        by_cases hpair132 : u = 3 * q + 2
        · left
          have hv_eq : v = 3 * q + 8 := by omega
          exact ⟨hpair132 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 3) (by omega) (by omega), hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega), hgap (3 * q + 7) (by omega) (by omega)⟩
        · right
          by_cases hpair133 : u = 3 * q + 3
          · left
            have hv_eq : v = 3 * q + 7 := by omega
            exact ⟨hpair133 ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 4) (by omega) (by omega), hgap (3 * q + 5) (by omega) (by omega), hgap (3 * q + 6) (by omega) (by omega)⟩
          · right
            have hu_eq : u = 3 * q + 4 := by omega
            have hv_eq : v = 3 * q + 6 := by omega
            exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (3 * q + 5) (by omega) (by omega)⟩

private lemma c3_70_f1184 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 8 * q + 11 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (4 * q + 7 ∈ Set.range a) ∨ (4 * q + 8 ∈ Set.range a)) (hrb : (4 * q + 7 ∈ Set.range a) ∨ (4 * q + 8 ∈ Set.range a)) :
    (8 * q + 11 ∈ Set.range a) ∨ ((4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)) ∨ ((4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)) ∨ ((4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)) ∨ ((4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)) ∨ ((4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)) ∨ ((4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)) := by
  by_cases htgt : (8 * q + 11 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 8 * q + 11) (lo := 4 * q + 0) (hi := 4 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨4 * q + 7, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨4 * q + 7, by omega, by omega, hrb⟩)
    by_cases hpair135 : u = 4 * q + 0
    · left
      have hv_eq : v = 4 * q + 11 := by omega
      exact ⟨hpair135 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 1) (by omega) (by omega), hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega), hgap (4 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair136 : u = 4 * q + 1
      · left
        have hv_eq : v = 4 * q + 10 := by omega
        exact ⟨hpair136 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 2) (by omega) (by omega), hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega), hgap (4 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair137 : u = 4 * q + 2
        · left
          have hv_eq : v = 4 * q + 9 := by omega
          exact ⟨hpair137 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 3) (by omega) (by omega), hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega), hgap (4 * q + 8) (by omega) (by omega)⟩
        · right
          by_cases hpair138 : u = 4 * q + 3
          · left
            have hv_eq : v = 4 * q + 8 := by omega
            exact ⟨hpair138 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 4) (by omega) (by omega), hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega), hgap (4 * q + 7) (by omega) (by omega)⟩
          · right
            by_cases hpair139 : u = 4 * q + 4
            · left
              have hv_eq : v = 4 * q + 7 := by omega
              exact ⟨hpair139 ▸ huA, hv_eq ▸ hvA, hgap (4 * q + 5) (by omega) (by omega), hgap (4 * q + 6) (by omega) (by omega)⟩
            · right
              have hu_eq : u = 4 * q + 5 := by omega
              have hv_eq : v = 4 * q + 6 := by omega
              exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA⟩

private lemma c3_70_f1209 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 12 * q + 14 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a)) (hrb : (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a)) :
    (12 * q + 14 ∈ Set.range a) ∨ ((6 * q + 3 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)) ∨ ((6 * q + 4 ∈ Set.range a) ∧ (6 * q + 10 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a)) ∨ ((6 * q + 5 ∈ Set.range a) ∧ (6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a)) ∨ ((6 * q + 6 ∈ Set.range a) ∧ (6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a)) := by
  by_cases htgt : (12 * q + 14 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 12 * q + 14) (lo := 6 * q + 0) (hi := 6 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨6 * q + 6, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨6 * q + 6, by omega, by omega, hrb⟩)
    by_cases hpair141 : u = 6 * q + 3
    · left
      have hv_eq : v = 6 * q + 11 := by omega
      exact ⟨hpair141 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 4) (by omega) (by omega), hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega), hgap (6 * q + 8) (by omega) (by omega), hgap (6 * q + 9) (by omega) (by omega), hgap (6 * q + 10) (by omega) (by omega)⟩
    · right
      by_cases hpair142 : u = 6 * q + 4
      · left
        have hv_eq : v = 6 * q + 10 := by omega
        exact ⟨hpair142 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 5) (by omega) (by omega), hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega), hgap (6 * q + 8) (by omega) (by omega), hgap (6 * q + 9) (by omega) (by omega)⟩
      · right
        by_cases hpair143 : u = 6 * q + 5
        · left
          have hv_eq : v = 6 * q + 9 := by omega
          exact ⟨hpair143 ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 6) (by omega) (by omega), hgap (6 * q + 7) (by omega) (by omega), hgap (6 * q + 8) (by omega) (by omega)⟩
        · right
          have hu_eq : u = 6 * q + 6 := by omega
          have hv_eq : v = 6 * q + 8 := by omega
          exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 7) (by omega) (by omega)⟩

private lemma c3_70_f1213 (a : ℕ → ℕ) (hmono : StrictMono a) (q : ℕ) (hq : 1 ≤ q)
    (hd2 : 12 * q + 20 ∉ Erdos839LogUB64_99.D2 a)
    (hlb : (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a)) (hrb : (6 * q + 9 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a)) :
    (12 * q + 20 ∈ Set.range a) ∨ ((6 * q + 9 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)) := by
  by_cases htgt : (12 * q + 20 ∈ Set.range a)
  · exact Or.inl htgt
  · right
    obtain ⟨u, v, hlo, huv, hhi, hsum, huA, hvA, hgap⟩ := Erdos839LogUB64_99.d2_witness_of_blocked hmono
      (s := 12 * q + 20) (lo := 6 * q + 0) (hi := 6 * q + 12)
      (by omega) hd2 htgt
      (fun i1 i2 hi12 hlt => ⟨6 * q + 6, by omega, by omega, hlb⟩)
      (fun i1 i2 hi12 hge => ⟨6 * q + 9, by omega, by omega, hrb⟩)
    have hu_eq : u = 6 * q + 9 := by omega
    have hv_eq : v = 6 * q + 11 := by omega
    exact ⟨hu_eq ▸ huA, hv_eq ▸ hvA, hgap (6 * q + 10) (by omega) (by omega)⟩

/-- **Core Hit Theorem (`c3_70`):** For every strictly increasing positive
    SOCF sequence `a` and every `q ≥ 1`, some `(m, i) ∈ cPairs_c3_70` has `m*q + i ∈ D2 a`. -/
theorem l6_hit_d2_c3_70 (a : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ a n) (hmono : StrictMono a) (hsocf : Erdos839V2.SumOfConsecutiveFree a)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ p ∈ cPairs_c3_70, p.1 * q + p.2 ∈ Erdos839LogUB64_99.D2 a := by
  by_contra hno
  push_neg at hno
  have hnd : ∀ m i : ℕ, (m, i) ∈ cPairs_c3_70 → m * q + i ∉ Erdos839LogUB64_99.D2 a :=
    fun m i hm => hno (m, i) hm
  have c0 : (1 * q + 0 ∈ Set.range a) ∨ (1 * q + 1 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 0) (by omega)
      (hnd 1 0 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 1 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c1 : (1 * q + 2 ∈ Set.range a) ∨ (1 * q + 3 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 1 * q + 2) (by omega)
      (hnd 1 2 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 1 3 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c2 : (2 * q + 1 ∈ Set.range a) ∨ (2 * q + 2 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 2 * q + 1) (by omega)
      (hnd 2 1 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 2 2 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c3 : (3 * q + 5 ∈ Set.range a) ∨ (3 * q + 6 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 3 * q + 5) (by omega)
      (hnd 3 5 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 3 6 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c4 : (4 * q + 7 ∈ Set.range a) ∨ (4 * q + 8 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 4 * q + 7) (by omega)
      (hnd 4 7 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 4 8 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c5 : (6 * q + 6 ∈ Set.range a) ∨ (6 * q + 7 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 6 * q + 6) (by omega)
      (hnd 6 6 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 6 7 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    simpa [Nat.add_assoc] using this
  have c6 : (6 * q + 9 ∈ Set.range a) ∨ (6 * q + 10 ∈ Set.range a) := by
    have := Erdos839LogUB64_99.no00_of_not_D2 hmono (y := 6 * q + 9) (by omega)
      (hnd 6 9 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      (hnd 6 10 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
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
  let w114 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a)
  let w115 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 2 ∈ Set.range a)
  let w116 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w117 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w118 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 3 ∈ Set.range a)
  let w119 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w120 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w121 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a)
  let w122 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)
  let w123 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w124 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w125 : Prop := (2 * q + 3 ∈ Set.range a) ∧ (2 * q + 4 ∈ Set.range a)
  let w126 : Prop := (2 * q + 0 ∈ Set.range a) ∧ (2 * q + 8 ∈ Set.range a) ∧ ¬(2 * q + 1 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 7 ∈ Set.range a)
  let w127 : Prop := (2 * q + 1 ∈ Set.range a) ∧ (2 * q + 7 ∈ Set.range a) ∧ ¬(2 * q + 2 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 6 ∈ Set.range a)
  let w128 : Prop := (2 * q + 2 ∈ Set.range a) ∧ (2 * q + 6 ∈ Set.range a) ∧ ¬(2 * q + 3 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a) ∧ ¬(2 * q + 5 ∈ Set.range a)
  let w129 : Prop := (2 * q + 3 ∈ Set.range a) ∧ (2 * q + 5 ∈ Set.range a) ∧ ¬(2 * q + 4 ∈ Set.range a)
  let w130 : Prop := (3 * q + 0 ∈ Set.range a) ∧ (3 * q + 10 ∈ Set.range a) ∧ ¬(3 * q + 1 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 9 ∈ Set.range a)
  let w131 : Prop := (3 * q + 1 ∈ Set.range a) ∧ (3 * q + 9 ∈ Set.range a) ∧ ¬(3 * q + 2 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 8 ∈ Set.range a)
  let w132 : Prop := (3 * q + 2 ∈ Set.range a) ∧ (3 * q + 8 ∈ Set.range a) ∧ ¬(3 * q + 3 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 7 ∈ Set.range a)
  let w133 : Prop := (3 * q + 3 ∈ Set.range a) ∧ (3 * q + 7 ∈ Set.range a) ∧ ¬(3 * q + 4 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a) ∧ ¬(3 * q + 6 ∈ Set.range a)
  let w134 : Prop := (3 * q + 4 ∈ Set.range a) ∧ (3 * q + 6 ∈ Set.range a) ∧ ¬(3 * q + 5 ∈ Set.range a)
  let w135 : Prop := (4 * q + 0 ∈ Set.range a) ∧ (4 * q + 11 ∈ Set.range a) ∧ ¬(4 * q + 1 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 10 ∈ Set.range a)
  let w136 : Prop := (4 * q + 1 ∈ Set.range a) ∧ (4 * q + 10 ∈ Set.range a) ∧ ¬(4 * q + 2 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 9 ∈ Set.range a)
  let w137 : Prop := (4 * q + 2 ∈ Set.range a) ∧ (4 * q + 9 ∈ Set.range a) ∧ ¬(4 * q + 3 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 8 ∈ Set.range a)
  let w138 : Prop := (4 * q + 3 ∈ Set.range a) ∧ (4 * q + 8 ∈ Set.range a) ∧ ¬(4 * q + 4 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a) ∧ ¬(4 * q + 7 ∈ Set.range a)
  let w139 : Prop := (4 * q + 4 ∈ Set.range a) ∧ (4 * q + 7 ∈ Set.range a) ∧ ¬(4 * q + 5 ∈ Set.range a) ∧ ¬(4 * q + 6 ∈ Set.range a)
  let w140 : Prop := (4 * q + 5 ∈ Set.range a) ∧ (4 * q + 6 ∈ Set.range a)
  let w141 : Prop := (6 * q + 3 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 4 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)
  let w142 : Prop := (6 * q + 4 ∈ Set.range a) ∧ (6 * q + 10 ∈ Set.range a) ∧ ¬(6 * q + 5 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 9 ∈ Set.range a)
  let w143 : Prop := (6 * q + 5 ∈ Set.range a) ∧ (6 * q + 9 ∈ Set.range a) ∧ ¬(6 * q + 6 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a) ∧ ¬(6 * q + 8 ∈ Set.range a)
  let w144 : Prop := (6 * q + 6 ∈ Set.range a) ∧ (6 * q + 8 ∈ Set.range a) ∧ ¬(6 * q + 7 ∈ Set.range a)
  let w145 : Prop := (6 * q + 9 ∈ Set.range a) ∧ (6 * q + 11 ∈ Set.range a) ∧ ¬(6 * q + 10 ∈ Set.range a)
  have c7 := c3_70_c7 a hpos hmono hsocf q
  have c8 := c3_70_c8 a hpos hmono hsocf q
  have c9 := c3_70_c9 a hpos hmono hsocf q
  have c18 := c3_70_c18 a hpos hmono hsocf q
  have c19 := c3_70_c19 a hpos hmono hsocf q
  have c27 := c3_70_c27 a hpos hmono hsocf q
  have c43 := c3_70_c43 a hpos hmono hsocf q
  have c44 := c3_70_c44 a hpos hmono hsocf q
  have c68 := c3_70_c68 a hpos hmono hsocf q
  have c113 := c3_70_c113 a hpos hmono hsocf q
  have c114 := c3_70_c114 a hpos hmono hsocf q
  have c115 := c3_70_c115 a hpos hmono hsocf q
  have c116 := c3_70_c116 a hpos hmono hsocf q
  have c122 := c3_70_c122 a hpos hmono hsocf q
  have c123 := c3_70_c123 a hpos hmono hsocf q
  have c124 := c3_70_c124 a hpos hmono hsocf q
  have c129 := c3_70_c129 a hpos hmono hsocf q
  have c130 := c3_70_c130 a hpos hmono hsocf q
  have c134 := c3_70_c134 a hpos hmono hsocf q
  have c163 := c3_70_c163 a hpos hmono hsocf q
  have c164 := c3_70_c164 a hpos hmono hsocf q
  have c165 := c3_70_c165 a hpos hmono hsocf q
  have c169 := c3_70_c169 a hpos hmono hsocf q
  have c175 := c3_70_c175 a hpos hmono hsocf q
  have c176 := c3_70_c176 a hpos hmono hsocf q
  have c178 := c3_70_c178 a hpos hmono hsocf q
  have c303 := c3_70_c303 a hpos hmono hsocf q
  have c304 := c3_70_c304 a hpos hmono hsocf q
  have c311 := c3_70_c311 a hpos hmono hsocf q
  have c437 := c3_70_c437 a hpos hmono hsocf q
  have c442 := c3_70_c442 a hpos hmono hsocf q
  have c708 := c3_70_c708 a hpos hmono hsocf q
  have c722 := c3_70_c722 a hpos hmono hsocf q
  have c723 := c3_70_c723 a hpos hmono hsocf q
  have c728 := c3_70_c728 a hpos hmono hsocf q
  have c729 := c3_70_c729 a hpos hmono hsocf q
  have c733 := c3_70_c733 a hpos hmono hsocf q
  have c883 := c3_70_c883 a hpos hmono hsocf q
  have c916 := c3_70_c916 a hpos hmono hsocf q
  have c919 := c3_70_c919 a hpos hmono hsocf q
  have c921 := c3_70_c921 a hpos hmono hsocf q
  have c974 := c3_70_c974 a hpos hmono hsocf q
  have c982 := c3_70_c982 a hpos hmono hsocf q
  have c986 := c3_70_c986 a hpos hmono hsocf q
  have c988 : ¬w105 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c989 : ¬w105 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w105
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c990 : (2 * q + 1 ∈ Set.range a) ∨ w105 := c3_70_f990 a hmono q hq (hnd 2 1 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c991 : ¬w106 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c992 : ¬w106 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c993 : ¬w106 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w106
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c994 : (2 * q + 2 ∈ Set.range a) ∨ w106 := c3_70_f994 a hmono q hq (hnd 2 2 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c995 : ¬w107 ∨ (1 * q + 0 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c996 : ¬w107 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c997 : ¬w107 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c998 : ¬w107 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w107
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c999 : ¬w108 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w108
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1000 : ¬w108 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w108
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1001 : (2 * q + 3 ∈ Set.range a) ∨ w107 ∨ w108 := c3_70_f1001 a hmono q hq (hnd 2 3 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1004 : ¬w109 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1005 : ¬w109 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1006 : ¬w109 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w109
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1007 : ¬w110 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1008 : ¬w110 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1009 : ¬w110 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w110
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1010 : (2 * q + 4 ∈ Set.range a) ∨ w109 ∨ w110 := c3_70_f1010 a hmono q hq (hnd 2 4 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1013 : ¬w111 ∨ ¬(1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1014 : ¬w111 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1015 : ¬w111 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w111
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1017 : ¬w112 ∨ (1 * q + 1 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1019 : ¬w112 ∨ ¬(1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1020 : ¬w112 ∨ ¬(1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w112
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1021 : ¬w113 ∨ (1 * q + 2 ∈ Set.range a) := by
    by_cases hw : w113
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1022 : ¬w113 ∨ (1 * q + 3 ∈ Set.range a) := by
    by_cases hw : w113
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1023 : (2 * q + 5 ∈ Set.range a) ∨ w111 ∨ w112 ∨ w113 := c3_70_f1023 a hmono q hq (hnd 2 5 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c0 c0
  have c1025 : ¬w114 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1026 : ¬w114 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1027 : ¬w114 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w114
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1028 : ¬w115 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1029 : ¬w115 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w115
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1030 : (4 * q + 3 ∈ Set.range a) ∨ w114 ∨ w115 := c3_70_f1030 a hmono q hq (hnd 4 3 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1032 : ¬w116 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1033 : ¬w116 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1034 : ¬w116 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1035 : ¬w116 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1036 : ¬w116 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w116
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c1037 : ¬w117 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1038 : ¬w117 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1039 : ¬w117 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1040 : ¬w117 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w117
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1041 : ¬w118 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1042 : ¬w118 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w118
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1043 : (4 * q + 5 ∈ Set.range a) ∨ w116 ∨ w117 ∨ w118 := c3_70_f1043 a hmono q hq (hnd 4 5 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1046 : ¬w119 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1047 : ¬w119 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1048 : ¬w119 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1049 : ¬w119 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1050 : ¬w119 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w119
    · exact Or.inr hw.2.2.2.2.2.2
    · exact Or.inl hw
  have c1051 : ¬w120 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1052 : ¬w120 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1053 : ¬w120 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1054 : ¬w120 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1055 : ¬w120 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w120
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1056 : ¬w121 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1057 : ¬w121 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1058 : ¬w121 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w121
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1059 : (4 * q + 6 ∈ Set.range a) ∨ w119 ∨ w120 ∨ w121 := c3_70_f1059 a hmono q hq (hnd 4 6 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1062 : ¬w122 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1063 : ¬w122 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1064 : ¬w122 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1065 : ¬w122 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1066 : ¬w122 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w122
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1068 : ¬w123 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1070 : ¬w123 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1071 : ¬w123 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1072 : ¬w123 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1073 : ¬w123 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w123
    · exact Or.inr hw.2.2.2.2.2
    · exact Or.inl hw
  have c1074 : ¬w124 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1075 : ¬w124 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1076 : ¬w124 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1077 : ¬w124 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w124
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1078 : ¬w125 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1079 : ¬w125 ∨ (2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w125
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1080 : (4 * q + 7 ∈ Set.range a) ∨ w122 ∨ w123 ∨ w124 ∨ w125 := c3_70_f1080 a hmono q hq (hnd 4 7 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1083 : ¬w126 ∨ ¬(2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1084 : ¬w126 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1085 : ¬w126 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1086 : ¬w126 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1087 : ¬w126 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w126
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1090 : ¬w127 ∨ (2 * q + 1 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1092 : ¬w127 ∨ ¬(2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1093 : ¬w127 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1094 : ¬w127 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1095 : ¬w127 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w127
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1097 : ¬w128 ∨ (2 * q + 2 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1098 : ¬w128 ∨ (2 * q + 6 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1099 : ¬w128 ∨ ¬(2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1100 : ¬w128 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1101 : ¬w128 ∨ ¬(2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w128
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1102 : ¬w129 ∨ (2 * q + 3 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1103 : ¬w129 ∨ (2 * q + 5 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1104 : ¬w129 ∨ ¬(2 * q + 4 ∈ Set.range a) := by
    by_cases hw : w129
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1105 : (4 * q + 8 ∈ Set.range a) ∨ w126 ∨ w127 ∨ w128 ∨ w129 := c3_70_f1105 a hmono q hq (hnd 4 8 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c2 c2
  have c1106 : ¬w130 ∨ (3 * q + 0 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1107 : ¬w130 ∨ (3 * q + 10 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1108 : ¬w130 ∨ ¬(3 * q + 1 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1109 : ¬w130 ∨ ¬(3 * q + 2 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1110 : ¬w130 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1111 : ¬w130 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1112 : ¬w130 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1113 : ¬w130 ∨ ¬(3 * q + 6 ∈ Set.range a) := by
    by_cases hw : w130
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1117 : ¬w131 ∨ (3 * q + 1 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1118 : ¬w131 ∨ (3 * q + 9 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1119 : ¬w131 ∨ ¬(3 * q + 2 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1120 : ¬w131 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1121 : ¬w131 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1122 : ¬w131 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1123 : ¬w131 ∨ ¬(3 * q + 6 ∈ Set.range a) := by
    by_cases hw : w131
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1126 : ¬w132 ∨ (3 * q + 2 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1127 : ¬w132 ∨ (3 * q + 8 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1128 : ¬w132 ∨ ¬(3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1129 : ¬w132 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1130 : ¬w132 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1131 : ¬w132 ∨ ¬(3 * q + 6 ∈ Set.range a) := by
    by_cases hw : w132
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1133 : ¬w133 ∨ (3 * q + 3 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1134 : ¬w133 ∨ (3 * q + 7 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1135 : ¬w133 ∨ ¬(3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1136 : ¬w133 ∨ ¬(3 * q + 5 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1137 : ¬w133 ∨ ¬(3 * q + 6 ∈ Set.range a) := by
    by_cases hw : w133
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1138 : ¬w134 ∨ (3 * q + 4 ∈ Set.range a) := by
    by_cases hw : w134
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1141 : (6 * q + 10 ∈ Set.range a) ∨ w130 ∨ w131 ∨ w132 ∨ w133 ∨ w134 := c3_70_f1141 a hmono q hq (hnd 6 10 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c3 c3
  have c1146 : ¬w135 ∨ ¬(4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1148 : ¬w135 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1149 : ¬w135 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1150 : ¬w135 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1151 : ¬w135 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w135
    · exact Or.inr hw.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1157 : ¬w136 ∨ ¬(4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1159 : ¬w136 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1160 : ¬w136 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1161 : ¬w136 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1162 : ¬w136 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w136
    · exact Or.inr hw.2.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1166 : ¬w137 ∨ ¬(4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1168 : ¬w137 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1169 : ¬w137 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1170 : ¬w137 ∨ ¬(4 * q + 7 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1171 : ¬w137 ∨ ¬(4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w137
    · exact Or.inr hw.2.2.2.2.2.2.2
    · exact Or.inl hw
  have c1172 : ¬w138 ∨ (4 * q + 3 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1173 : ¬w138 ∨ (4 * q + 8 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1175 : ¬w138 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1176 : ¬w138 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w138
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1178 : ¬w139 ∨ (4 * q + 4 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1180 : ¬w139 ∨ ¬(4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1181 : ¬w139 ∨ ¬(4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w139
    · exact Or.inr hw.2.2.2
    · exact Or.inl hw
  have c1182 : ¬w140 ∨ (4 * q + 5 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1183 : ¬w140 ∨ (4 * q + 6 ∈ Set.range a) := by
    by_cases hw : w140
    · exact Or.inr hw.2
    · exact Or.inl hw
  have c1184 : (8 * q + 11 ∈ Set.range a) ∨ w135 ∨ w136 ∨ w137 ∨ w138 ∨ w139 ∨ w140 := c3_70_f1184 a hmono q hq (hnd 8 11 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c4 c4
  have c1187 : ¬w141 ∨ ¬(6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1188 : ¬w141 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1189 : ¬w141 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1190 : ¬w141 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1191 : ¬w141 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1192 : ¬w141 ∨ ¬(6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.2.2.2.1
    · exact Or.inl hw
  have c1193 : ¬w141 ∨ ¬(6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w141
    · exact Or.inr hw.2.2.2.2.2.2.2.2
    · exact Or.inl hw
  have c1194 : ¬w142 ∨ (6 * q + 4 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1195 : ¬w142 ∨ (6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1196 : ¬w142 ∨ ¬(6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1197 : ¬w142 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1198 : ¬w142 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.1
    · exact Or.inl hw
  have c1199 : ¬w142 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.2.1
    · exact Or.inl hw
  have c1200 : ¬w142 ∨ ¬(6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w142
    · exact Or.inr hw.2.2.2.2.2.2
    · exact Or.inl hw
  have c1201 : ¬w143 ∨ (6 * q + 5 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1202 : ¬w143 ∨ (6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1203 : ¬w143 ∨ ¬(6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.1
    · exact Or.inl hw
  have c1204 : ¬w143 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.2.1
    · exact Or.inl hw
  have c1205 : ¬w143 ∨ ¬(6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w143
    · exact Or.inr hw.2.2.2.2
    · exact Or.inl hw
  have c1206 : ¬w144 ∨ (6 * q + 6 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1207 : ¬w144 ∨ (6 * q + 8 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1208 : ¬w144 ∨ ¬(6 * q + 7 ∈ Set.range a) := by
    by_cases hw : w144
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1209 : (12 * q + 14 ∈ Set.range a) ∨ w141 ∨ w142 ∨ w143 ∨ w144 := c3_70_f1209 a hmono q hq (hnd 12 14 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c5 c5
  have c1210 : ¬w145 ∨ (6 * q + 9 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.1
    · exact Or.inl hw
  have c1211 : ¬w145 ∨ (6 * q + 11 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.2.1
    · exact Or.inl hw
  have c1212 : ¬w145 ∨ ¬(6 * q + 10 ∈ Set.range a) := by
    by_cases hw : w145
    · exact Or.inr hw.2.2
    · exact Or.inl hw
  have c1213 : (12 * q + 20 ∈ Set.range a) ∨ w145 := c3_70_f1213 a hmono q hq (hnd 12 20 (by simp only [cPairs_c3_70, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) c5 c6
  exact unsat_core_c3_70
    (1 * q + 0 ∈ Set.range a) (1 * q + 1 ∈ Set.range a) (1 * q + 2 ∈ Set.range a) (1 * q + 3 ∈ Set.range a)
    (2 * q + 1 ∈ Set.range a) (2 * q + 2 ∈ Set.range a) (2 * q + 3 ∈ Set.range a) (2 * q + 4 ∈ Set.range a)
    (2 * q + 5 ∈ Set.range a) (2 * q + 6 ∈ Set.range a) (3 * q + 0 ∈ Set.range a) (3 * q + 1 ∈ Set.range a)
    (3 * q + 2 ∈ Set.range a) (3 * q + 3 ∈ Set.range a) (3 * q + 4 ∈ Set.range a) (3 * q + 5 ∈ Set.range a)
    (3 * q + 6 ∈ Set.range a) (3 * q + 7 ∈ Set.range a) (3 * q + 8 ∈ Set.range a) (3 * q + 9 ∈ Set.range a)
    (3 * q + 10 ∈ Set.range a) (4 * q + 3 ∈ Set.range a) (4 * q + 4 ∈ Set.range a) (4 * q + 5 ∈ Set.range a)
    (4 * q + 6 ∈ Set.range a) (4 * q + 7 ∈ Set.range a) (4 * q + 8 ∈ Set.range a) (4 * q + 9 ∈ Set.range a)
    (6 * q + 4 ∈ Set.range a) (6 * q + 5 ∈ Set.range a) (6 * q + 6 ∈ Set.range a) (6 * q + 7 ∈ Set.range a)
    (6 * q + 8 ∈ Set.range a) (6 * q + 9 ∈ Set.range a) (6 * q + 10 ∈ Set.range a) (6 * q + 11 ∈ Set.range a)
    (8 * q + 8 ∈ Set.range a) (8 * q + 10 ∈ Set.range a) (8 * q + 11 ∈ Set.range a) (8 * q + 12 ∈ Set.range a)
    (8 * q + 13 ∈ Set.range a) (8 * q + 14 ∈ Set.range a) (8 * q + 15 ∈ Set.range a) (12 * q + 14 ∈ Set.range a)
    (12 * q + 17 ∈ Set.range a) (12 * q + 19 ∈ Set.range a) (12 * q + 20 ∈ Set.range a) (12 * q + 21 ∈ Set.range a)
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
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c18 c19 c27 c43 c44 c68
    c113 c114 c115 c116 c122 c123 c124 c129 c130 c134 c163 c164 c165 c169 c175 c176
    c178 c303 c304 c311 c437 c442 c708 c722 c723 c728 c729 c733 c883 c916 c919 c921
    c974 c982 c986 c988 c989 c990 c991 c992 c993 c994 c995 c996 c997 c998 c999 c1000
    c1001 c1004 c1005 c1006 c1007 c1008 c1009 c1010 c1013 c1014 c1015 c1017 c1019 c1020 c1021 c1022
    c1023 c1025 c1026 c1027 c1028 c1029 c1030 c1032 c1033 c1034 c1035 c1036 c1037 c1038 c1039 c1040
    c1041 c1042 c1043 c1046 c1047 c1048 c1049 c1050 c1051 c1052 c1053 c1054 c1055 c1056 c1057 c1058
    c1059 c1062 c1063 c1064 c1065 c1066 c1068 c1070 c1071 c1072 c1073 c1074 c1075 c1076 c1077 c1078
    c1079 c1080 c1083 c1084 c1085 c1086 c1087 c1090 c1092 c1093 c1094 c1095 c1097 c1098 c1099 c1100
    c1101 c1102 c1103 c1104 c1105 c1106 c1107 c1108 c1109 c1110 c1111 c1112 c1113 c1117 c1118 c1119
    c1120 c1121 c1122 c1123 c1126 c1127 c1128 c1129 c1130 c1131 c1133 c1134 c1135 c1136 c1137 c1138
    c1141 c1146 c1148 c1149 c1150 c1151 c1157 c1159 c1160 c1161 c1162 c1166 c1168 c1169 c1170 c1171
    c1172 c1173 c1175 c1176 c1178 c1180 c1181 c1182 c1183 c1184 c1187 c1188 c1189 c1190 c1191 c1192
    c1193 c1194 c1195 c1196 c1197 c1198 c1199 c1200 c1201 c1202 c1203 c1204 c1205 c1206 c1207 c1208
    c1209 c1210 c1211 c1212 c1213


lemma c3_70_p2_sum : ∑ p ∈ cPairs_c3_70, p.2 = 138 := by decide
lemma c3_70_bounds : ∀ p ∈ cPairs_c3_70, 1 ≤ p.1 ∧ p.1 ≤ 12 ∧ p.2 ≤ 20 := by decide
lemma c3_70_dvd24 : ∀ p ∈ cPairs_c3_70, p.1 ∣ 24 := by decide

end LogUB179C3_70
