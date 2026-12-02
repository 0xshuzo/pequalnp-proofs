import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_8259_aux.Shape

abbrev Rows := BitVec 9
def lut (u0 u1 u2 u3 : Bool) (a b : Rows) : Rows :=
  (if u0 then ~~~(a ||| b) else 0) ||| (if u1 then (~~~a) &&& b else 0) |||
  (if u2 then a &&& (~~~b) else 0) ||| (if u3 then a &&& b else 0)

def runShape (ops : BitVec 192) : Rows :=
  let w0 : Rows := 0
  let w1 : Rows := 2
  let w2 : Rows := 0
  let w3 : Rows := 0
  let w4 : Rows := 0
  let w5 : Rows := 0
  let w6 : Rows := 0
  let w7 : Rows := 0
  let w8 : Rows := 30
  let w9 : Rows := 104
  let w10 : Rows := 448
  let w11 : Rows := 0
  let w12 : Rows := 0
  let w13 : Rows := 0
  let w14 : Rows := 0
  let w15 : Rows := 0
  let w16 : Rows := 0
  let w17 : Rows := 272
  let w18 : Rows := 0
  let w19 : Rows := 0
  let w20 : Rows := 0
  let w21 : Rows := 0
  let w22 : Rows := 0
  let w23 : Rows := 0
  let w24 := lut (ops.getLsbD 0) (ops.getLsbD 1) (ops.getLsbD 2) (ops.getLsbD 3) w0 w2
  let w25 := lut (ops.getLsbD 4) (ops.getLsbD 5) (ops.getLsbD 6) (ops.getLsbD 7) w24 w8
  let w26 := lut (ops.getLsbD 8) (ops.getLsbD 9) (ops.getLsbD 10) (ops.getLsbD 11) w1 w25
  let w27 := lut (ops.getLsbD 12) (ops.getLsbD 13) (ops.getLsbD 14) (ops.getLsbD 15) w2 w4
  let w28 := lut (ops.getLsbD 16) (ops.getLsbD 17) (ops.getLsbD 18) (ops.getLsbD 19) w27 w15
  let w29 := lut (ops.getLsbD 20) (ops.getLsbD 21) (ops.getLsbD 22) (ops.getLsbD 23) w3 w28
  let w30 := lut (ops.getLsbD 24) (ops.getLsbD 25) (ops.getLsbD 26) (ops.getLsbD 27) w4 w6
  let w31 := lut (ops.getLsbD 28) (ops.getLsbD 29) (ops.getLsbD 30) (ops.getLsbD 31) w30 w22
  let w32 := lut (ops.getLsbD 32) (ops.getLsbD 33) (ops.getLsbD 34) (ops.getLsbD 35) w5 w31
  let w33 := lut (ops.getLsbD 36) (ops.getLsbD 37) (ops.getLsbD 38) (ops.getLsbD 39) w6 w8
  let w34 := lut (ops.getLsbD 40) (ops.getLsbD 41) (ops.getLsbD 42) (ops.getLsbD 43) w33 w14
  let w35 := lut (ops.getLsbD 44) (ops.getLsbD 45) (ops.getLsbD 46) (ops.getLsbD 47) w7 w34
  let w36 := lut (ops.getLsbD 48) (ops.getLsbD 49) (ops.getLsbD 50) (ops.getLsbD 51) w4 w10
  let w37 := lut (ops.getLsbD 52) (ops.getLsbD 53) (ops.getLsbD 54) (ops.getLsbD 55) w36 w12
  let w38 := lut (ops.getLsbD 56) (ops.getLsbD 57) (ops.getLsbD 58) (ops.getLsbD 59) w11 w37
  let w39 := lut (ops.getLsbD 60) (ops.getLsbD 61) (ops.getLsbD 62) (ops.getLsbD 63) w0 w13
  let w40 := lut (ops.getLsbD 64) (ops.getLsbD 65) (ops.getLsbD 66) (ops.getLsbD 67) w12 w39
  let w41 := lut (ops.getLsbD 68) (ops.getLsbD 69) (ops.getLsbD 70) (ops.getLsbD 71) w14 w20
  let w42 := lut (ops.getLsbD 72) (ops.getLsbD 73) (ops.getLsbD 74) (ops.getLsbD 75) w13 w41
  let w43 := lut (ops.getLsbD 76) (ops.getLsbD 77) (ops.getLsbD 78) (ops.getLsbD 79) w14 w16
  let w44 := lut (ops.getLsbD 80) (ops.getLsbD 81) (ops.getLsbD 82) (ops.getLsbD 83) w15 w43
  let w45 := lut (ops.getLsbD 84) (ops.getLsbD 85) (ops.getLsbD 86) (ops.getLsbD 87) w6 w17
  let w46 := lut (ops.getLsbD 88) (ops.getLsbD 89) (ops.getLsbD 90) (ops.getLsbD 91) w45 w19
  let w47 := lut (ops.getLsbD 92) (ops.getLsbD 93) (ops.getLsbD 94) (ops.getLsbD 95) w18 w46
  let w48 := lut (ops.getLsbD 96) (ops.getLsbD 97) (ops.getLsbD 98) (ops.getLsbD 99) w2 w20
  let w49 := lut (ops.getLsbD 100) (ops.getLsbD 101) (ops.getLsbD 102) (ops.getLsbD 103) w19 w48
  let w50 := lut (ops.getLsbD 104) (ops.getLsbD 105) (ops.getLsbD 106) (ops.getLsbD 107) w9 w20
  let w51 := lut (ops.getLsbD 108) (ops.getLsbD 109) (ops.getLsbD 110) (ops.getLsbD 111) w50 w22
  let w52 := lut (ops.getLsbD 112) (ops.getLsbD 113) (ops.getLsbD 114) (ops.getLsbD 115) w21 w51
  let w53 := lut (ops.getLsbD 116) (ops.getLsbD 117) (ops.getLsbD 118) (ops.getLsbD 119) w0 w16
  let w54 := lut (ops.getLsbD 120) (ops.getLsbD 121) (ops.getLsbD 122) (ops.getLsbD 123) w53 w22
  let w55 := lut (ops.getLsbD 124) (ops.getLsbD 125) (ops.getLsbD 126) (ops.getLsbD 127) w23 w54
  let w56 := lut (ops.getLsbD 128) (ops.getLsbD 129) (ops.getLsbD 130) (ops.getLsbD 131) w9 w17
  let w57 := lut (ops.getLsbD 132) (ops.getLsbD 133) (ops.getLsbD 134) (ops.getLsbD 135) w8 w10
  let w58 := lut (ops.getLsbD 136) (ops.getLsbD 137) (ops.getLsbD 138) (ops.getLsbD 139) w57 w16
  let w59 := lut (ops.getLsbD 140) (ops.getLsbD 141) (ops.getLsbD 142) (ops.getLsbD 143) w56 w58
  let w60 := lut (ops.getLsbD 144) (ops.getLsbD 145) (ops.getLsbD 146) (ops.getLsbD 147) w26 w29
  let w61 := lut (ops.getLsbD 148) (ops.getLsbD 149) (ops.getLsbD 150) (ops.getLsbD 151) w60 w32
  let w62 := lut (ops.getLsbD 152) (ops.getLsbD 153) (ops.getLsbD 154) (ops.getLsbD 155) w61 w35
  let w63 := lut (ops.getLsbD 156) (ops.getLsbD 157) (ops.getLsbD 158) (ops.getLsbD 159) w62 w38
  let w64 := lut (ops.getLsbD 160) (ops.getLsbD 161) (ops.getLsbD 162) (ops.getLsbD 163) w63 w40
  let w65 := lut (ops.getLsbD 164) (ops.getLsbD 165) (ops.getLsbD 166) (ops.getLsbD 167) w64 w42
  let w66 := lut (ops.getLsbD 168) (ops.getLsbD 169) (ops.getLsbD 170) (ops.getLsbD 171) w65 w44
  let w67 := lut (ops.getLsbD 172) (ops.getLsbD 173) (ops.getLsbD 174) (ops.getLsbD 175) w66 w47
  let w68 := lut (ops.getLsbD 176) (ops.getLsbD 177) (ops.getLsbD 178) (ops.getLsbD 179) w67 w49
  let w69 := lut (ops.getLsbD 180) (ops.getLsbD 181) (ops.getLsbD 182) (ops.getLsbD 183) w68 w52
  let w70 := lut (ops.getLsbD 184) (ops.getLsbD 185) (ops.getLsbD 186) (ops.getLsbD 187) w69 w55
  let w71 := lut (ops.getLsbD 188) (ops.getLsbD 189) (ops.getLsbD 190) (ops.getLsbD 191) w70 w59
  w71

theorem rejects (ops : BitVec 192) : runShape ops ≠ 330 := by
  unfold runShape lut
  bv_decide
end PEqualNP.Outside.L_meta_8259_aux.Shape
