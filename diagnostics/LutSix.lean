import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.LutCore9838
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def lut {n : Nat} (o : BitVec 4) (a b : BitVec n) : BitVec n :=
    (if o.getLsbD 0 then ~~~(a ||| b) else 0) |||
    (if o.getLsbD 1 then (~~~a) &&& b else 0) |||
    (if o.getLsbD 2 then a &&& (~~~b) else 0) |||
    (if o.getLsbD 3 then a &&& b else 0)

-- Donor 0, replace operand 0 of gate 122 with signal 47.
-- Rows 0 549755813888 16384 1073758208 8589950976 549755830272 9663692800
def trace0 (o68 o69 o70 o71 o86 o87 o88 o89 o110 o111 o112 o113 o114 o140 o63 o64 o65 o66 o67 o145 o45 o44 o46 o47 o120 o121 o122 o123 o147 o151 o100 o101 o102 o103 o104 o129 o130 o131 o132 o133 o135 o40 o41 o42 o43 o48 o49 o50 o51 o52 o146 o83 o81 o82 o84 o85 o76 o77 o78 o79 o80 o136 o137 o97 o95 o96 o98 o99 o141 o53 o54 o55 o56 o57 o106 o107 o105 o108 o109 o138 o72 o73 o74 o75 o139 o117 o115 o116 o118 o119 o91 o90 o92 o93 o94 o142 o143 o144 o58 o59 o60 o61 o62 o124 o125 o126 o127 o128 o134 o148 o149 o150 o152 : BitVec 4) : BitVec 7 :=
  let v68 := lut o68 0#7 0#7
  let v69 := lut o69 0#7 0#7
  let v70 := lut o70 v68 v69
  let v71 := lut o71 0#7 v70
  let v86 := lut o86 0#7 0#7
  let v87 := lut o87 v86 0#7
  let v88 := lut o88 0#7 v87
  let v89 := lut o89 0#7 v88
  let v110 := lut o110 0#7 0#7
  let v111 := lut o111 124#7 v110
  let v112 := lut o112 0#7 0#7
  let v113 := lut o113 v111 v112
  let v114 := lut o114 72#7 v113
  let v140 := lut o140 v89 v114
  let v63 := lut o63 0#7 0#7
  let v64 := lut o64 v63 124#7
  let v65 := lut o65 v64 0#7
  let v66 := lut o66 0#7 v65
  let v67 := lut o67 0#7 v66
  let v145 := lut o145 v140 v67
  let v45 := lut o45 0#7 0#7
  let v44 := lut o44 0#7 124#7
  let v46 := lut o46 v45 v44
  let v47 := lut o47 80#7 v46
  let v120 := lut o120 0#7 0#7
  let v121 := lut o121 0#7 v120
  let v122 := lut o122 v47 v121
  let v123 := lut o123 34#7 v122
  let v147 := lut o147 v145 v123
  let v151 := lut o151 v71 v147
  let v100 := lut o100 0#7 0#7
  let v101 := lut o101 0#7 0#7
  let v102 := lut o102 v100 v101
  let v103 := lut o103 v102 0#7
  let v104 := lut o104 0#7 v103
  let v129 := lut o129 0#7 0#7
  let v130 := lut o130 0#7 v129
  let v131 := lut o131 0#7 0#7
  let v132 := lut o132 v130 v131
  let v133 := lut o133 0#7 v132
  let v135 := lut o135 v104 v133
  let v40 := lut o40 0#7 0#7
  let v41 := lut o41 0#7 v40
  let v42 := lut o42 0#7 v41
  let v43 := lut o43 0#7 v42
  let v48 := lut o48 0#7 0#7
  let v49 := lut o49 0#7 0#7
  let v50 := lut o50 v48 v49
  let v51 := lut o51 0#7 v50
  let v52 := lut o52 0#7 v51
  let v146 := lut o146 v43 v52
  let v83 := lut o83 0#7 0#7
  let v81 := lut o81 0#7 0#7
  let v82 := lut o82 0#7 v81
  let v84 := lut o84 v83 v82
  let v85 := lut o85 0#7 v84
  let v76 := lut o76 0#7 0#7
  let v77 := lut o77 v76 0#7
  let v78 := lut o78 0#7 v77
  let v79 := lut o79 0#7 v78
  let v80 := lut o80 0#7 v79
  let v136 := lut o136 v85 v80
  let v137 := lut o137 v136 v47
  let v97 := lut o97 0#7 0#7
  let v95 := lut o95 0#7 0#7
  let v96 := lut o96 0#7 v95
  let v98 := lut o98 v97 v96
  let v99 := lut o99 0#7 v98
  let v141 := lut o141 v137 v99
  let v53 := lut o53 0#7 0#7
  let v54 := lut o54 0#7 0#7
  let v55 := lut o55 0#7 v54
  let v56 := lut o56 v53 v55
  let v57 := lut o57 0#7 v56
  let v106 := lut o106 0#7 0#7
  let v107 := lut o107 0#7 v106
  let v105 := lut o105 0#7 0#7
  let v108 := lut o108 v107 v105
  let v109 := lut o109 0#7 v108
  let v138 := lut o138 v57 v109
  let v72 := lut o72 0#7 0#7
  let v73 := lut o73 0#7 0#7
  let v74 := lut o74 v72 v73
  let v75 := lut o75 0#7 v74
  let v139 := lut o139 v138 v75
  let v117 := lut o117 0#7 0#7
  let v115 := lut o115 0#7 0#7
  let v116 := lut o116 0#7 v115
  let v118 := lut o118 v117 v116
  let v119 := lut o119 0#7 v118
  let v91 := lut o91 0#7 0#7
  let v90 := lut o90 0#7 0#7
  let v92 := lut o92 v91 v90
  let v93 := lut o93 0#7 v92
  let v94 := lut o94 0#7 v93
  let v142 := lut o142 v119 v94
  let v143 := lut o143 v139 v142
  let v144 := lut o144 v141 v143
  let v58 := lut o58 0#7 0#7
  let v59 := lut o59 0#7 v58
  let v60 := lut o60 v59 0#7
  let v61 := lut o61 0#7 v60
  let v62 := lut o62 0#7 v61
  let v124 := lut o124 0#7 0#7
  let v125 := lut o125 0#7 0#7
  let v126 := lut o126 0#7 v125
  let v127 := lut o127 v124 v126
  let v128 := lut o128 0#7 v127
  let v134 := lut o134 v62 v128
  let v148 := lut o148 v144 v134
  let v149 := lut o149 v146 v148
  let v150 := lut o150 v135 v149
  let v152 := lut o152 v151 v150
  v152
theorem excludes0 (o68 o69 o70 o71 o86 o87 o88 o89 o110 o111 o112 o113 o114 o140 o63 o64 o65 o66 o67 o145 o45 o44 o46 o47 o120 o121 o122 o123 o147 o151 o100 o101 o102 o103 o104 o129 o130 o131 o132 o133 o135 o40 o41 o42 o43 o48 o49 o50 o51 o52 o146 o83 o81 o82 o84 o85 o76 o77 o78 o79 o80 o136 o137 o97 o95 o96 o98 o99 o141 o53 o54 o55 o56 o57 o106 o107 o105 o108 o109 o138 o72 o73 o74 o75 o139 o117 o115 o116 o118 o119 o91 o90 o92 o93 o94 o142 o143 o144 o58 o59 o60 o61 o62 o124 o125 o126 o127 o128 o134 o148 o149 o150 o152 : BitVec 4) :
    trace0 o68 o69 o70 o71 o86 o87 o88 o89 o110 o111 o112 o113 o114 o140 o63 o64 o65 o66 o67 o145 o45 o44 o46 o47 o120 o121 o122 o123 o147 o151 o100 o101 o102 o103 o104 o129 o130 o131 o132 o133 o135 o40 o41 o42 o43 o48 o49 o50 o51 o52 o146 o83 o81 o82 o84 o85 o76 o77 o78 o79 o80 o136 o137 o97 o95 o96 o98 o99 o141 o53 o54 o55 o56 o57 o106 o107 o105 o108 o109 o138 o72 o73 o74 o75 o139 o117 o115 o116 o118 o119 o91 o90 o92 o93 o94 o142 o143 o144 o58 o59 o60 o61 o62 o124 o125 o126 o127 o128 o134 o148 o149 o150 o152 ≠ 120#7 := by
  unfold trace0 lut
  bv_decide

end PEqualNP.Outside.LutCore9838
