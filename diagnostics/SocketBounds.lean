import Std.Tactic.BVDecide
namespace PEqualNP.Outside.Grant20580.SocketBounds

-- Base physical tape SHA-256 b7f0206c71a8f5744b33ed62e692fbf4322c13fc3c1ffb0ea30b7c73b1b48793. A free Boolean is assigned to each raw socket of the varied shore for the selected stripe.
def word0 (x : BitVec 42) : BitVec 32 :=
  let z64 : BitVec 32 := (if x.getLsbD 0 then (4294967295 : BitVec 32) else 0) ||| 256
  let z65 : BitVec 32 := 8192 ||| z64
  let z66 : BitVec 32 := 2048 ||| 1073741824
  let z67 : BitVec 32 := (if x.getLsbD 1 then (4294967295 : BitVec 32) else 0) ||| z66
  let z68 : BitVec 32 := 512 ||| z67
  let z69 : BitVec 32 := z68 ||| z65
  let z70 : BitVec 32 := (if x.getLsbD 2 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 3 then (4294967295 : BitVec 32) else 0)
  let z71 : BitVec 32 := 1024 ||| z70
  let z72 : BitVec 32 := z71 ||| z69
  let z73 : BitVec 32 := (if x.getLsbD 4 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 5 then (4294967295 : BitVec 32) else 0)
  let z74 : BitVec 32 := z73 ||| z65
  let z75 : BitVec 32 := (if x.getLsbD 6 then (4294967295 : BitVec 32) else 0) ||| 4
  let z76 : BitVec 32 := 134217728 ||| z67
  let z77 : BitVec 32 := z76 ||| z75
  let z78 : BitVec 32 := z77 ||| z74
  let z79 : BitVec 32 := (if x.getLsbD 7 then (4294967295 : BitVec 32) else 0) ||| 2
  let z80 : BitVec 32 := 67108864 ||| z79
  let z81 : BitVec 32 := (if x.getLsbD 8 then (4294967295 : BitVec 32) else 0) ||| z80
  let z82 : BitVec 32 := (if x.getLsbD 9 then (4294967295 : BitVec 32) else 0) ||| z81
  let z83 : BitVec 32 := (if x.getLsbD 10 then (4294967295 : BitVec 32) else 0) ||| 16
  let z84 : BitVec 32 := 8 ||| z83
  let z85 : BitVec 32 := (if x.getLsbD 11 then (4294967295 : BitVec 32) else 0) ||| z84
  let z86 : BitVec 32 := 32 ||| 134217728
  let z87 : BitVec 32 := z86 ||| 8388608
  let z88 : BitVec 32 := (if x.getLsbD 12 then (4294967295 : BitVec 32) else 0) ||| z83
  let z89 : BitVec 32 := 2147483648 ||| z88
  let z90 : BitVec 32 := 16384 ||| z81
  let z91 : BitVec 32 := (if x.getLsbD 13 then (4294967295 : BitVec 32) else 0) ||| 32768
  let z92 : BitVec 32 := 128 ||| z91
  let z93 : BitVec 32 := 4194304 ||| z92
  let z94 : BitVec 32 := 65536 ||| z93
  let z95 : BitVec 32 := (if x.getLsbD 14 then (4294967295 : BitVec 32) else 0) ||| z94
  let z96 : BitVec 32 := 512 ||| z95
  let z97 : BitVec 32 := z96 ||| z90
  let z98 : BitVec 32 := z97 &&& z89
  let z99 : BitVec 32 := 536870912 ||| z98
  let z100 : BitVec 32 := (if x.getLsbD 15 then (4294967295 : BitVec 32) else 0) ||| z99
  let z101 : BitVec 32 := z100 ||| z87
  let z102 : BitVec 32 := z101 ||| z85
  let z103 : BitVec 32 := z102 &&& z82
  let z104 : BitVec 32 := 1048576 ||| z103
  let z105 : BitVec 32 := (if x.getLsbD 16 then (4294967295 : BitVec 32) else 0) ||| z104
  let z106 : BitVec 32 := (if x.getLsbD 17 then (4294967295 : BitVec 32) else 0) ||| z105
  let z107 : BitVec 32 := z106 &&& z78
  let z108 : BitVec 32 := (if x.getLsbD 18 then (4294967295 : BitVec 32) else 0) ||| z107
  let z109 : BitVec 32 := (if x.getLsbD 19 then (4294967295 : BitVec 32) else 0) ||| 67108864
  let z110 : BitVec 32 := 2147483648 ||| z109
  let z111 : BitVec 32 := 131072 ||| z110
  let z112 : BitVec 32 := z111 ||| z108
  let z113 : BitVec 32 := (if x.getLsbD 20 then (4294967295 : BitVec 32) else 0) ||| z112
  let z114 : BitVec 32 := z113 ||| z72
  let z115 : BitVec 32 := (if x.getLsbD 21 then (4294967295 : BitVec 32) else 0) ||| 2097152
  let z116 : BitVec 32 := z115 &&& z114
  let z117 : BitVec 32 := (if x.getLsbD 22 then (4294967295 : BitVec 32) else 0) ||| z116
  let z118 : BitVec 32 := z117 ||| 268435456
  let z119 : BitVec 32 := (if x.getLsbD 23 then (4294967295 : BitVec 32) else 0) ||| z118
  let z120 : BitVec 32 := 4194304 ||| z119
  let z121 : BitVec 32 := z113 ||| z120
  let z122 : BitVec 32 := 16 ||| z121
  let z123 : BitVec 32 := z77 &&& z122
  let z124 : BitVec 32 := (if x.getLsbD 24 then (4294967295 : BitVec 32) else 0) ||| z123
  let z125 : BitVec 32 := z85 ||| z93
  let z126 : BitVec 32 := (if x.getLsbD 25 then (4294967295 : BitVec 32) else 0) ||| 512
  let z127 : BitVec 32 := z126 ||| (if x.getLsbD 26 then (4294967295 : BitVec 32) else 0)
  let z128 : BitVec 32 := 128 ||| z127
  let z129 : BitVec 32 := (if x.getLsbD 27 then (4294967295 : BitVec 32) else 0) ||| 524288
  let z130 : BitVec 32 := z129 ||| z128
  let z131 : BitVec 32 := 8192 ||| z130
  let z132 : BitVec 32 := z131 ||| z125
  let z133 : BitVec 32 := 1048576 ||| 4096
  let z134 : BitVec 32 := 16384 ||| z133
  let z135 : BitVec 32 := z74 ||| z134
  let z136 : BitVec 32 := (if x.getLsbD 28 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 29 then (4294967295 : BitVec 32) else 0)
  let z137 : BitVec 32 := z136 ||| 2048
  let z138 : BitVec 32 := z122 ||| z129
  let z139 : BitVec 32 := (if x.getLsbD 30 then (4294967295 : BitVec 32) else 0) ||| 64
  let z140 : BitVec 32 := z95 ||| z139
  let z141 : BitVec 32 := z140 &&& z138
  let z142 : BitVec 32 := 32768 ||| z141
  let z143 : BitVec 32 := z142 ||| z100
  let z144 : BitVec 32 := z143 ||| z137
  let z145 : BitVec 32 := z144 ||| z135
  let z146 : BitVec 32 := z85 ||| z108
  let z147 : BitVec 32 := z75 ||| z115
  let z148 : BitVec 32 := z147 ||| z146
  let z149 : BitVec 32 := z148 &&& z145
  let z150 : BitVec 32 := 32 ||| z149
  let z151 : BitVec 32 := 1073741824 ||| z150
  let z152 : BitVec 32 := (if x.getLsbD 31 then (4294967295 : BitVec 32) else 0) ||| z151
  let z153 : BitVec 32 := z152 &&& z132
  let z154 : BitVec 32 := z153 ||| z124
  let z155 : BitVec 32 := z71 ||| 4096
  let z156 : BitVec 32 := z135 &&& z155
  let z157 : BitVec 32 := (if x.getLsbD 32 then (4294967295 : BitVec 32) else 0) ||| 8388608
  let z158 : BitVec 32 := z157 ||| z156
  let z159 : BitVec 32 := z139 ||| z158
  let z160 : BitVec 32 := z72 &&& z159
  let z161 : BitVec 32 := z102 ||| z140
  let z162 : BitVec 32 := (if x.getLsbD 33 then (4294967295 : BitVec 32) else 0) &&& z161
  let z163 : BitVec 32 := z162 ||| z160
  let z164 : BitVec 32 := z96 ||| z134
  let z165 : BitVec 32 := 524288 ||| z146
  let z166 : BitVec 32 := z165 ||| z164
  let z167 : BitVec 32 := 1024 ||| z157
  let z168 : BitVec 32 := 256 ||| z167
  let z169 : BitVec 32 := 4 ||| z168
  let z170 : BitVec 32 := z169 ||| z166
  let z171 : BitVec 32 := 1 ||| z154
  let z172 : BitVec 32 := (if x.getLsbD 34 then (4294967295 : BitVec 32) else 0) ||| z171
  let z173 : BitVec 32 := z172 &&& z170
  let z174 : BitVec 32 := z112 ||| z137
  let z175 : BitVec 32 := z86 ||| z129
  let z176 : BitVec 32 := (if x.getLsbD 35 then (4294967295 : BitVec 32) else 0) ||| z104
  let z177 : BitVec 32 := z176 ||| z175
  let z178 : BitVec 32 := z177 &&& z174
  let z179 : BitVec 32 := z178 ||| z173
  let z180 : BitVec 32 := (if x.getLsbD 36 then (4294967295 : BitVec 32) else 0) ||| 262144
  let z181 : BitVec 32 := z180 &&& z94
  let z182 : BitVec 32 := z181 ||| z179
  let z183 : BitVec 32 := 33554432 ||| z100
  let z184 : BitVec 32 := z167 ||| z183
  let z185 : BitVec 32 := (if x.getLsbD 37 then (4294967295 : BitVec 32) else 0) ||| z176
  let z186 : BitVec 32 := z152 ||| z185
  let z187 : BitVec 32 := z92 ||| z186
  let z188 : BitVec 32 := z187 &&& z184
  let z189 : BitVec 32 := z188 ||| z182
  let z190 : BitVec 32 := (if x.getLsbD 38 then (4294967295 : BitVec 32) else 0) ||| 65536
  let z191 : BitVec 32 := 1073741824 ||| z190
  let z192 : BitVec 32 := (if x.getLsbD 39 then (4294967295 : BitVec 32) else 0) ||| z191
  let z193 : BitVec 32 := z150 ||| z169
  let z194 : BitVec 32 := z119 ||| z193
  let z195 : BitVec 32 := z194 &&& z192
  let z196 : BitVec 32 := z195 ||| z189
  let z197 : BitVec 32 := z141 ||| z90
  let z198 : BitVec 32 := (if x.getLsbD 40 then (4294967295 : BitVec 32) else 0) ||| z131
  let z199 : BitVec 32 := z198 &&& z197
  let z200 : BitVec 32 := z73 ||| z118
  let z201 : BitVec 32 := 16777216 ||| z200
  let z202 : BitVec 32 := z144 &&& z201
  let z203 : BitVec 32 := z202 ||| z199
  let z204 : BitVec 32 := z88 ||| z115
  let z205 : BitVec 32 := z126 ||| z204
  let z206 : BitVec 32 := z205 ||| z171
  let z207 : BitVec 32 := (if x.getLsbD 41 then (4294967295 : BitVec 32) else 0) ||| z118
  let z208 : BitVec 32 := z191 ||| z207
  let z209 : BitVec 32 := z180 ||| z208
  let z210 : BitVec 32 := z209 &&& z206
  let z211 : BitVec 32 := z210 ||| z203
  let z212 : BitVec 32 := z211 ||| z196
  let z213 : BitVec 32 := z212 ||| z163
  z213

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_0_0 (x : BitVec 42) : (word0 x &&& 164355) ≠ 3 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_3_0 (x : BitVec 42) : (word0 x &&& 8431617) ≠ 2048 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_4_0 (x : BitVec 42) : (word0 x &&& 33555456) ≠ 33554432 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_4_1 (x : BitVec 42) : (word0 x &&& 278534) ≠ 2 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_7_0 (x : BitVec 42) : (word0 x &&& 4368) ≠ 4096 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_7_1 (x : BitVec 42) : (word0 x &&& 4194434) ≠ 2 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_7_2 (x : BitVec 42) : (word0 x &&& 8390152) ≠ 1024 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_7_3 (x : BitVec 42) : (word0 x &&& 268697600) ≠ 262144 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_9_0 (x : BitVec 42) : (word0 x &&& 41943040) ≠ 33554432 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_9_1 (x : BitVec 42) : (word0 x &&& 134251145) ≠ 520 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_9_2 (x : BitVec 42) : (word0 x &&& 558956608) ≠ 5242880 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_11_0 (x : BitVec 42) : (word0 x &&& 6307842) ≠ 4194306 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_12_0 (x : BitVec 42) : (word0 x &&& 1082138625) ≠ 8192 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_13_0 (x : BitVec 42) : (word0 x &&& 268697600) ≠ 262144 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_15_0 (x : BitVec 42) : (word0 x &&& 41943040) ≠ 33554432 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_15_1 (x : BitVec 42) : (word0 x &&& 24) ≠ 8 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_15_2 (x : BitVec 42) : (word0 x &&& 19955712) ≠ 1048576 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_18_0 (x : BitVec 42) : (word0 x &&& 1048658) ≠ 64 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_20_0 (x : BitVec 42) : (word0 x &&& 263170) ≠ 262144 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_21_0 (x : BitVec 42) : (word0 x &&& 807407648) ≠ 4128 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_22_0 (x : BitVec 42) : (word0 x &&& 32898) ≠ 130 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_22_1 (x : BitVec 42) : (word0 x &&& 1052672) ≠ 4096 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_22_2 (x : BitVec 42) : (word0 x &&& 327712) ≠ 262144 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_22_3 (x : BitVec 42) : (word0 x &&& 33555720) ≠ 1024 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_25_0 (x : BitVec 42) : (word0 x &&& 67108866) ≠ 2 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_25_1 (x : BitVec 42) : (word0 x &&& 2149591040) ≠ 8192 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_28_0 (x : BitVec 42) : (word0 x &&& 67108866) ≠ 2 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_29_0 (x : BitVec 42) : (word0 x &&& 851968) ≠ 262144 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_29_1 (x : BitVec 42) : (word0 x &&& 269484560) ≠ 512 := by
  unfold word0
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid0_29_2 (x : BitVec 42) : (word0 x &&& 675283076) ≠ 536871040 := by
  unfold word0
  bv_decide

def word1 (x : BitVec 55) : BitVec 32 :=
  let z64 : BitVec 32 := 131072 ||| (if x.getLsbD 0 then (4294967295 : BitVec 32) else 0)
  let z65 : BitVec 32 := (if x.getLsbD 1 then (4294967295 : BitVec 32) else 0) ||| z64
  let z66 : BitVec 32 := (if x.getLsbD 2 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 3 then (4294967295 : BitVec 32) else 0)
  let z67 : BitVec 32 := 2147483648 ||| z66
  let z68 : BitVec 32 := (if x.getLsbD 4 then (4294967295 : BitVec 32) else 0) ||| z67
  let z69 : BitVec 32 := z68 ||| z65
  let z70 : BitVec 32 := 1 ||| 524288
  let z71 : BitVec 32 := (if x.getLsbD 5 then (4294967295 : BitVec 32) else 0) ||| z70
  let z72 : BitVec 32 := z71 ||| z69
  let z73 : BitVec 32 := 2048 ||| 1073741824
  let z74 : BitVec 32 := z73 ||| z65
  let z75 : BitVec 32 := 4096 ||| (if x.getLsbD 6 then (4294967295 : BitVec 32) else 0)
  let z76 : BitVec 32 := (if x.getLsbD 7 then (4294967295 : BitVec 32) else 0) ||| z67
  let z77 : BitVec 32 := z76 ||| z75
  let z78 : BitVec 32 := z77 ||| z74
  let z79 : BitVec 32 := 1048576 ||| (if x.getLsbD 8 then (4294967295 : BitVec 32) else 0)
  let z80 : BitVec 32 := (if x.getLsbD 9 then (4294967295 : BitVec 32) else 0) ||| z79
  let z81 : BitVec 32 := 32 ||| z80
  let z82 : BitVec 32 := 16777216 ||| z81
  let z83 : BitVec 32 := 1024 ||| (if x.getLsbD 10 then (4294967295 : BitVec 32) else 0)
  let z84 : BitVec 32 := (if x.getLsbD 11 then (4294967295 : BitVec 32) else 0) ||| z83
  let z85 : BitVec 32 := 64 ||| z84
  let z86 : BitVec 32 := (if x.getLsbD 12 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 13 then (4294967295 : BitVec 32) else 0)
  let z87 : BitVec 32 := z86 ||| (if x.getLsbD 14 then (4294967295 : BitVec 32) else 0)
  let z88 : BitVec 32 := 8388608 ||| z83
  let z89 : BitVec 32 := (if x.getLsbD 15 then (4294967295 : BitVec 32) else 0) ||| z88
  let z90 : BitVec 32 := (if x.getLsbD 16 then (4294967295 : BitVec 32) else 0) ||| z81
  let z91 : BitVec 32 := 1 ||| (if x.getLsbD 17 then (4294967295 : BitVec 32) else 0)
  let z92 : BitVec 32 := (if x.getLsbD 18 then (4294967295 : BitVec 32) else 0) ||| z91
  let z93 : BitVec 32 := (if x.getLsbD 19 then (4294967295 : BitVec 32) else 0) ||| z92
  let z94 : BitVec 32 := (if x.getLsbD 20 then (4294967295 : BitVec 32) else 0) ||| z93
  let z95 : BitVec 32 := 2 ||| z94
  let z96 : BitVec 32 := (if x.getLsbD 21 then (4294967295 : BitVec 32) else 0) ||| z95
  let z97 : BitVec 32 := z96 ||| z90
  let z98 : BitVec 32 := z97 &&& z89
  let z99 : BitVec 32 := (if x.getLsbD 22 then (4294967295 : BitVec 32) else 0) ||| z98
  let z100 : BitVec 32 := 67108864 ||| z99
  let z101 : BitVec 32 := z100 ||| z87
  let z102 : BitVec 32 := z101 ||| z85
  let z103 : BitVec 32 := z102 &&& z82
  let z104 : BitVec 32 := (if x.getLsbD 23 then (4294967295 : BitVec 32) else 0) ||| z103
  let z105 : BitVec 32 := 32768 ||| z104
  let z106 : BitVec 32 := 268435456 ||| z105
  let z107 : BitVec 32 := z106 &&& z78
  let z108 : BitVec 32 := 256 ||| z107
  let z109 : BitVec 32 := 65536 ||| (if x.getLsbD 24 then (4294967295 : BitVec 32) else 0)
  let z110 : BitVec 32 := (if x.getLsbD 25 then (4294967295 : BitVec 32) else 0) ||| z109
  let z111 : BitVec 32 := (if x.getLsbD 26 then (4294967295 : BitVec 32) else 0) ||| z110
  let z112 : BitVec 32 := z111 ||| z108
  let z113 : BitVec 32 := 4194304 ||| z112
  let z114 : BitVec 32 := z113 ||| z72
  let z115 : BitVec 32 := 262144 ||| (if x.getLsbD 27 then (4294967295 : BitVec 32) else 0)
  let z116 : BitVec 32 := z115 &&& z114
  let z117 : BitVec 32 := 8192 ||| z116
  let z118 : BitVec 32 := z117 ||| (if x.getLsbD 28 then (4294967295 : BitVec 32) else 0)
  let z119 : BitVec 32 := 2 ||| z118
  let z120 : BitVec 32 := (if x.getLsbD 29 then (4294967295 : BitVec 32) else 0) ||| z119
  let z121 : BitVec 32 := z113 ||| z120
  let z122 : BitVec 32 := (if x.getLsbD 30 then (4294967295 : BitVec 32) else 0) ||| z121
  let z123 : BitVec 32 := z77 &&& z122
  let z124 : BitVec 32 := 33554432 ||| z123
  let z125 : BitVec 32 := z85 ||| z93
  let z126 : BitVec 32 := 32768 ||| (if x.getLsbD 31 then (4294967295 : BitVec 32) else 0)
  let z127 : BitVec 32 := z126 ||| 512
  let z128 : BitVec 32 := (if x.getLsbD 32 then (4294967295 : BitVec 32) else 0) ||| z127
  let z129 : BitVec 32 := 4 ||| (if x.getLsbD 33 then (4294967295 : BitVec 32) else 0)
  let z130 : BitVec 32 := z129 ||| z128
  let z131 : BitVec 32 := (if x.getLsbD 34 then (4294967295 : BitVec 32) else 0) ||| z130
  let z132 : BitVec 32 := z131 ||| z125
  let z133 : BitVec 32 := (if x.getLsbD 35 then (4294967295 : BitVec 32) else 0) ||| (if x.getLsbD 36 then (4294967295 : BitVec 32) else 0)
  let z134 : BitVec 32 := (if x.getLsbD 37 then (4294967295 : BitVec 32) else 0) ||| z133
  let z135 : BitVec 32 := z74 ||| z134
  let z136 : BitVec 32 := 8 ||| 16
  let z137 : BitVec 32 := z136 ||| (if x.getLsbD 38 then (4294967295 : BitVec 32) else 0)
  let z138 : BitVec 32 := z122 ||| z129
  let z139 : BitVec 32 := 512 ||| (if x.getLsbD 39 then (4294967295 : BitVec 32) else 0)
  let z140 : BitVec 32 := z95 ||| z139
  let z141 : BitVec 32 := z140 &&& z138
  let z142 : BitVec 32 := (if x.getLsbD 40 then (4294967295 : BitVec 32) else 0) ||| z141
  let z143 : BitVec 32 := z142 ||| z100
  let z144 : BitVec 32 := z143 ||| z137
  let z145 : BitVec 32 := z144 ||| z135
  let z146 : BitVec 32 := z85 ||| z108
  let z147 : BitVec 32 := z75 ||| z115
  let z148 : BitVec 32 := z147 ||| z146
  let z149 : BitVec 32 := z148 &&& z145
  let z150 : BitVec 32 := (if x.getLsbD 41 then (4294967295 : BitVec 32) else 0) ||| z149
  let z151 : BitVec 32 := (if x.getLsbD 42 then (4294967295 : BitVec 32) else 0) ||| z150
  let z152 : BitVec 32 := 268435456 ||| z151
  let z153 : BitVec 32 := z152 &&& z132
  let z154 : BitVec 32 := z153 ||| z124
  let z155 : BitVec 32 := z71 ||| (if x.getLsbD 43 then (4294967295 : BitVec 32) else 0)
  let z156 : BitVec 32 := z135 &&& z155
  let z157 : BitVec 32 := 16777216 ||| (if x.getLsbD 44 then (4294967295 : BitVec 32) else 0)
  let z158 : BitVec 32 := z157 ||| z156
  let z159 : BitVec 32 := z139 ||| z158
  let z160 : BitVec 32 := z72 &&& z159
  let z161 : BitVec 32 := z102 ||| z140
  let z162 : BitVec 32 := 134217728 &&& z161
  let z163 : BitVec 32 := z162 ||| z160
  let z164 : BitVec 32 := z96 ||| z134
  let z165 : BitVec 32 := (if x.getLsbD 45 then (4294967295 : BitVec 32) else 0) ||| z146
  let z166 : BitVec 32 := z165 ||| z164
  let z167 : BitVec 32 := (if x.getLsbD 46 then (4294967295 : BitVec 32) else 0) ||| z157
  let z168 : BitVec 32 := (if x.getLsbD 47 then (4294967295 : BitVec 32) else 0) ||| z167
  let z169 : BitVec 32 := (if x.getLsbD 48 then (4294967295 : BitVec 32) else 0) ||| z168
  let z170 : BitVec 32 := z169 ||| z166
  let z171 : BitVec 32 := (if x.getLsbD 49 then (4294967295 : BitVec 32) else 0) ||| z154
  let z172 : BitVec 32 := 2097152 ||| z171
  let z173 : BitVec 32 := z172 &&& z170
  let z174 : BitVec 32 := z112 ||| z137
  let z175 : BitVec 32 := z86 ||| z129
  let z176 : BitVec 32 := 536870912 ||| z104
  let z177 : BitVec 32 := z176 ||| z175
  let z178 : BitVec 32 := z177 &&& z174
  let z179 : BitVec 32 := z178 ||| z173
  let z180 : BitVec 32 := 16 ||| (if x.getLsbD 50 then (4294967295 : BitVec 32) else 0)
  let z181 : BitVec 32 := z180 &&& z94
  let z182 : BitVec 32 := z181 ||| z179
  let z183 : BitVec 32 := (if x.getLsbD 51 then (4294967295 : BitVec 32) else 0) ||| z100
  let z184 : BitVec 32 := z167 ||| z183
  let z185 : BitVec 32 := 65536 ||| z176
  let z186 : BitVec 32 := z152 ||| z185
  let z187 : BitVec 32 := z92 ||| z186
  let z188 : BitVec 32 := z187 &&& z184
  let z189 : BitVec 32 := z188 ||| z182
  let z190 : BitVec 32 := 16384 ||| (if x.getLsbD 52 then (4294967295 : BitVec 32) else 0)
  let z191 : BitVec 32 := (if x.getLsbD 53 then (4294967295 : BitVec 32) else 0) ||| z190
  let z192 : BitVec 32 := 64 ||| z191
  let z193 : BitVec 32 := z150 ||| z169
  let z194 : BitVec 32 := z119 ||| z193
  let z195 : BitVec 32 := z194 &&& z192
  let z196 : BitVec 32 := z195 ||| z189
  let z197 : BitVec 32 := z141 ||| z90
  let z198 : BitVec 32 := 8 ||| z131
  let z199 : BitVec 32 := z198 &&& z197
  let z200 : BitVec 32 := z73 ||| z118
  let z201 : BitVec 32 := (if x.getLsbD 54 then (4294967295 : BitVec 32) else 0) ||| z200
  let z202 : BitVec 32 := z144 &&& z201
  let z203 : BitVec 32 := z202 ||| z199
  let z204 : BitVec 32 := z88 ||| z115
  let z205 : BitVec 32 := z126 ||| z204
  let z206 : BitVec 32 := z205 ||| z171
  let z207 : BitVec 32 := 524288 ||| z118
  let z208 : BitVec 32 := z191 ||| z207
  let z209 : BitVec 32 := z180 ||| z208
  let z210 : BitVec 32 := z209 &&& z206
  let z211 : BitVec 32 := z210 ||| z203
  let z212 : BitVec 32 := z211 ||| z196
  let z213 : BitVec 32 := z212 ||| z163
  z213

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_0 (x : BitVec 55) : (word1 x &&& 1073743872) ≠ 2048 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_1 (x : BitVec 55) : (word1 x &&& 4202496) ≠ 4194304 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_2 (x : BitVec 55) : (word1 x &&& 536871040) ≠ 128 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_3 (x : BitVec 55) : (word1 x &&& 402719008) ≠ 268435456 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_4 (x : BitVec 55) : (word1 x &&& 35913728) ≠ 33554432 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_1_5 (x : BitVec 55) : (word1 x &&& 25690195) ≠ 8388625 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_3_0 (x : BitVec 55) : (word1 x &&& 2196480) ≠ 2129920 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_3_1 (x : BitVec 55) : (word1 x &&& 33821189) ≠ 33554944 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_5_0 (x : BitVec 55) : (word1 x &&& 35651584) ≠ 2097152 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_6_0 (x : BitVec 55) : (word1 x &&& 18097152) ≠ 270336 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_7_0 (x : BitVec 55) : (word1 x &&& 1610874881) ≠ 536870912 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_9_0 (x : BitVec 55) : (word1 x &&& 536936452) ≠ 536870912 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_10_0 (x : BitVec 55) : (word1 x &&& 144) ≠ 128 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_10_1 (x : BitVec 55) : (word1 x &&& 541065222) ≠ 541065216 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_12_0 (x : BitVec 55) : (word1 x &&& 262272) ≠ 128 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_12_1 (x : BitVec 55) : (word1 x &&& 4259840) ≠ 4194304 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_13_0 (x : BitVec 55) : (word1 x &&& 44040192) ≠ 33554432 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_18_0 (x : BitVec 55) : (word1 x &&& 524416) ≠ 128 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_18_1 (x : BitVec 55) : (word1 x &&& 4194560) ≠ 4194304 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_18_2 (x : BitVec 55) : (word1 x &&& 805306372) ≠ 536870912 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_18_3 (x : BitVec 55) : (word1 x &&& 1048608) ≠ 1048576 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_18_4 (x : BitVec 55) : (word1 x &&& 1126375424) ≠ 33562624 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_20_0 (x : BitVec 55) : (word1 x &&& 268730372) ≠ 32768 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_25_0 (x : BitVec 55) : (word1 x &&& 67928584) ≠ 33280 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_25_1 (x : BitVec 55) : (word1 x &&& 8466) ≠ 16 := by
  unfold word1
  bv_decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem forbid1_26_0 (x : BitVec 55) : (word1 x &&& 1073743872) ≠ 2048 := by
  unfold word1
  bv_decide

end PEqualNP.Outside.Grant20580.SocketBounds
