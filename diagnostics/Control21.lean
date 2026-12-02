import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_19144_aux.Control21

abbrev Panel := BitVec 11

def gate (left right : Bool) (a b : Panel) : Panel :=
  (a &&& b) ||| (if left then a else 0) ||| (if right then b else 0)

def evaluate (x y : BitVec 21) : Panel :=
  let w99 := gate (x.getLsbD 0) (y.getLsbD 0) 968#11 4#11
  let w100 := 0#11 ||| w99
  let w101 := 0#11 ||| w100
  let w102 := w101 ||| 16#11
  let w103 := w102 ||| 4#11
  let w104 := gate (x.getLsbD 1) (y.getLsbD 1) w103 704#11
  let w105 := 64#11 ||| w104
  let w106 := 0#11 ||| w105
  let w107 := 0#11 ||| w106
  let w108 := gate (x.getLsbD 2) (y.getLsbD 2) w107 768#11
  let w109 := 0#11 ||| w108
  let w113 := 128#11 ||| w109
  let w114 := 8#11 ||| w113
  let w115 := w114 ||| 1792#11
  let w116 := 0#11 ||| w115
  let w118 := gate (x.getLsbD 3) (y.getLsbD 3) 16#11 w116
  let w119 := 0#11 ||| w118
  let w120 := w119 ||| 1024#11
  let w121 := 0#11 ||| w120
  let w122 := 0#11 ||| w121
  let w123 := w114 ||| w122
  let w124 := 0#11 ||| w123
  let w125 := gate (x.getLsbD 4) (y.getLsbD 4) 512#11 w124
  let w126 := 1#11 ||| w125
  let w141 := w124 ||| 0#11
  let w144 := gate (x.getLsbD 5) (y.getLsbD 5) 40#11 w141
  let w145 := 8#11 ||| w144
  let w146 := w145 ||| w101
  let w147 := w146 ||| 0#11
  let w148 := w147 ||| 320#11
  let w149 := 4#11 ||| w109
  let w151 := 16#11 ||| w149
  let w152 := gate (x.getLsbD 6) (y.getLsbD 6) w151 w148
  let w153 := 0#11 ||| w152
  let w154 := 512#11 ||| w153
  let w155 := 0#11 ||| w154
  let w156 := gate (x.getLsbD 7) (y.getLsbD 7) w155 44#11
  let w157 := w156 ||| w126
  let w159 := 1024#11 ||| w157
  let w160 := gate (x.getLsbD 8) (y.getLsbD 8) 320#11 w159
  let w162 := 16#11 ||| w160
  let w163 := 32#11 ||| w162
  let w164 := gate (x.getLsbD 9) (y.getLsbD 9) 1792#11 w163
  let w165 := w103 ||| 40#11
  let w166 := gate (x.getLsbD 10) (y.getLsbD 10) 2#11 w165
  let w167 := w166 ||| w164
  let w169 := 0#11 ||| w149
  let w170 := w169 ||| 328#11
  let w174 := 16#11 ||| w170
  let w175 := 0#11 ||| w157
  let w176 := 8#11 ||| w175
  let w177 := gate (x.getLsbD 11) (y.getLsbD 11) w176 w159
  let w178 := 0#11 ||| w177
  let w179 := 0#11 ||| w178
  let w180 := gate (x.getLsbD 12) (y.getLsbD 12) w179 w174
  let w181 := w113 ||| 0#11
  let w183 := 0#11 ||| w105
  let w184 := w183 ||| 0#11
  let w185 := gate (x.getLsbD 13) (y.getLsbD 13) w184 w181
  let w186 := w185 ||| w180
  let w187 := 8#11 ||| w176
  let w190 := gate (x.getLsbD 14) (y.getLsbD 14) 2#11 w187
  let w191 := w190 ||| w186
  let w192 := 0#11 ||| w101
  let w193 := w192 ||| 0#11
  let w194 := 16#11 ||| w193
  let w195 := 128#11 ||| w183
  let w196 := w155 ||| w195
  let w197 := 8#11 ||| w196
  let w198 := gate (x.getLsbD 15) (y.getLsbD 15) w197 w194
  let w199 := w198 ||| w191
  let w203 := w153 ||| 16#11
  let w204 := w121 ||| w203
  let w205 := gate (x.getLsbD 16) (y.getLsbD 16) w204 512#11
  let w206 := w205 ||| w199
  let w208 := 0#11 ||| w183
  let w209 := 0#11 ||| w120
  let w210 := w209 ||| w208
  let w211 := 576#11 ||| w210
  let w212 := gate (x.getLsbD 17) (y.getLsbD 17) w211 34#11
  let w213 := w212 ||| w206
  let w214 := w144 ||| 0#11
  let w215 := w214 ||| 960#11
  let w217 := gate (x.getLsbD 18) (y.getLsbD 18) 32#11 w215
  let w218 := 0#11 ||| w120
  let w219 := 37#11 ||| w218
  let w220 := gate (x.getLsbD 19) (y.getLsbD 19) w147 w219
  let w221 := w220 ||| w217
  let w224 := 20#11 ||| w178
  let w225 := 1024#11 ||| w120
  let w226 := 512#11 ||| w225
  let w227 := 2#11 ||| w226
  let w228 := gate (x.getLsbD 20) (y.getLsbD 20) w227 w224
  let w229 := w228 ||| w221
  let w230 := w229 ||| w213
  let w231 := w230 ||| w167
  w231

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem noProjection (x y : BitVec 21) (h : evaluate x y = 0#11) : x = y := by
  unfold evaluate gate at h
  bv_decide (config := { timeout := 90 })

end PEqualNP.Outside.L_meta_19144_aux.Control21
