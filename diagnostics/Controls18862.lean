import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace Controls18862
def ordinary (x : BitVec 26) : Bool :=
  let w0 := x.getLsbD 0
  let w1 := x.getLsbD 1
  let w2 := x.getLsbD 2
  let w3 := x.getLsbD 3
  let w4 := x.getLsbD 4
  let w5 := x.getLsbD 5
  let w6 := x.getLsbD 6
  let w7 := x.getLsbD 7
  let w8 := x.getLsbD 8
  let w9 := x.getLsbD 9
  let w10 := x.getLsbD 10
  let w11 := x.getLsbD 11
  let w12 := x.getLsbD 12
  let w13 := x.getLsbD 13
  let w14 := x.getLsbD 14
  let w15 := x.getLsbD 15
  let w16 := x.getLsbD 16
  let w17 := x.getLsbD 17
  let w18 := x.getLsbD 18
  let w19 := x.getLsbD 19
  let w20 := x.getLsbD 20
  let w21 := x.getLsbD 21
  let w22 := x.getLsbD 22
  let w23 := x.getLsbD 23
  let w24 := x.getLsbD 24
  let w25 := x.getLsbD 25
  let w26 := w0 || w1
  let w27 := w26 || w3
  let w28 := w27 || w9
  let w29 := w13 && w28
  let w30 := w0 || w2
  let w31 := w30 || w8
  let w32 := w31 || w12
  let w33 := w14 && w32
  let w34 := w1 || w7
  let w35 := w34 || w11
  let w36 := w35 || w12
  let w37 := w15 && w36
  let w38 := w0 || w6
  let w39 := w38 || w10
  let w40 := w39 || w11
  let w41 := w16 && w40
  let w42 := w5 || w9
  let w43 := w42 || w10
  let w44 := w43 || w12
  let w45 := w17 && w44
  let w46 := w4 || w8
  let w47 := w46 || w9
  let w48 := w47 || w11
  let w49 := w18 && w48
  let w50 := w3 || w7
  let w51 := w50 || w8
  let w52 := w51 || w10
  let w53 := w19 && w52
  let w54 := w2 || w6
  let w55 := w54 || w7
  let w56 := w55 || w9
  let w57 := w20 && w56
  let w58 := w1 || w5
  let w59 := w58 || w6
  let w60 := w59 || w8
  let w61 := w21 && w60
  let w62 := w0 || w4
  let w63 := w62 || w5
  let w64 := w63 || w7
  let w65 := w22 && w64
  let w66 := w3 || w4
  let w67 := w66 || w6
  let w68 := w67 || w12
  let w69 := w23 && w68
  let w70 := w2 || w3
  let w71 := w70 || w5
  let w72 := w71 || w11
  let w73 := w24 && w72
  let w74 := w1 || w2
  let w75 := w74 || w4
  let w76 := w75 || w10
  let w77 := w25 && w76
  let w78 := w29 || w33
  let w79 := w78 || w37
  let w80 := w79 || w41
  let w81 := w80 || w45
  let w82 := w81 || w49
  let w83 := w82 || w53
  let w84 := w83 || w57
  let w85 := w84 || w61
  let w86 := w85 || w65
  let w87 := w86 || w69
  let w88 := w87 || w73
  let w89 := w88 || w77
  w89 && w89
def mixed65 (x : BitVec 26) : Bool :=
  let w0 := x.getLsbD 0
  let w1 := x.getLsbD 1
  let w2 := x.getLsbD 2
  let w3 := x.getLsbD 3
  let w4 := x.getLsbD 4
  let w5 := x.getLsbD 5
  let w6 := x.getLsbD 6
  let w7 := x.getLsbD 7
  let w8 := x.getLsbD 8
  let w9 := x.getLsbD 9
  let w10 := x.getLsbD 10
  let w11 := x.getLsbD 11
  let w12 := x.getLsbD 12
  let w13 := x.getLsbD 13
  let w14 := x.getLsbD 14
  let w15 := x.getLsbD 15
  let w16 := x.getLsbD 16
  let w17 := x.getLsbD 17
  let w18 := x.getLsbD 18
  let w19 := x.getLsbD 19
  let w20 := x.getLsbD 20
  let w21 := x.getLsbD 21
  let w22 := x.getLsbD 22
  let w23 := x.getLsbD 23
  let w24 := x.getLsbD 24
  let w25 := x.getLsbD 25
  let w26 := w13 || w14
  let w27 := w26 || w16
  let w28 := w27 || w22
  let w29 := w0 && w28
  let w30 := w1 || w3
  let w31 := w30 || w9
  let w32 := w13 && w31
  let w33 := w2 || w8
  let w34 := w33 || w12
  let w35 := w14 && w34
  let w36 := w6 || w10
  let w37 := w36 || w11
  let w38 := w16 && w37
  let w39 := w5 || w9
  let w40 := w39 || w10
  let w41 := w40 || w12
  let w42 := w17 && w41
  let w43 := w4 || w8
  let w44 := w43 || w9
  let w45 := w44 || w11
  let w46 := w18 && w45
  let w47 := w3 || w7
  let w48 := w47 || w8
  let w49 := w48 || w10
  let w50 := w19 && w49
  let w51 := w2 || w6
  let w52 := w51 || w7
  let w53 := w52 || w9
  let w54 := w20 && w53
  let w55 := w1 || w5
  let w56 := w55 || w6
  let w57 := w56 || w8
  let w58 := w21 && w57
  let w59 := w4 || w5
  let w60 := w59 || w7
  let w61 := w22 && w60
  let w62 := w3 || w4
  let w63 := w62 || w6
  let w64 := w63 || w12
  let w65 := w23 && w64
  let w66 := w2 || w3
  let w67 := w66 || w5
  let w68 := w67 || w11
  let w69 := w24 && w68
  let w70 := w1 || w2
  let w71 := w70 || w4
  let w72 := w71 || w10
  let w73 := w25 && w72
  let w74 := w29 || w32
  let w75 := w74 || w35
  let w76 := w75 || w38
  let w77 := w76 || w42
  let w78 := w77 || w46
  let w79 := w78 || w50
  let w80 := w79 || w54
  let w81 := w80 || w58
  let w82 := w81 || w61
  let w83 := w82 || w65
  let w84 := w83 || w69
  let w85 := w84 || w73
  let w86 := w85 || w15
  let w87 := w1 || w7
  let w88 := w87 || w11
  let w89 := w88 || w12
  let w90 := w85 || w89
  w86 && w90
def overflow (x : BitVec 26) : Bool :=
  let w0 := x.getLsbD 0
  let w1 := x.getLsbD 1
  let w2 := x.getLsbD 2
  let w3 := x.getLsbD 3
  let w4 := x.getLsbD 4
  let w5 := x.getLsbD 5
  let w6 := x.getLsbD 6
  let w7 := x.getLsbD 7
  let w8 := x.getLsbD 8
  let w9 := x.getLsbD 9
  let w10 := x.getLsbD 10
  let w11 := x.getLsbD 11
  let w12 := x.getLsbD 12
  let w13 := x.getLsbD 13
  let w14 := x.getLsbD 14
  let w15 := x.getLsbD 15
  let w16 := x.getLsbD 16
  let w17 := x.getLsbD 17
  let w18 := x.getLsbD 18
  let w19 := x.getLsbD 19
  let w20 := x.getLsbD 20
  let w21 := x.getLsbD 21
  let w22 := x.getLsbD 22
  let w23 := x.getLsbD 23
  let w24 := x.getLsbD 24
  let w25 := x.getLsbD 25
  let w26 := w1 || w3
  let w27 := w26 || w9
  let w28 := w13 && w27
  let w29 := w0 || w8
  let w30 := w29 || w12
  let w31 := w14 && w30
  let w32 := w1 || w7
  let w33 := w32 || w11
  let w34 := w33 || w12
  let w35 := w15 && w34
  let w36 := w0 || w6
  let w37 := w36 || w10
  let w38 := w37 || w11
  let w39 := w16 && w38
  let w40 := w5 || w9
  let w41 := w40 || w10
  let w42 := w41 || w12
  let w43 := w17 && w42
  let w44 := w4 || w8
  let w45 := w44 || w9
  let w46 := w45 || w11
  let w47 := w18 && w46
  let w48 := w3 || w7
  let w49 := w48 || w8
  let w50 := w49 || w10
  let w51 := w19 && w50
  let w52 := w2 || w6
  let w53 := w52 || w7
  let w54 := w53 || w9
  let w55 := w20 && w54
  let w56 := w1 || w5
  let w57 := w56 || w6
  let w58 := w57 || w8
  let w59 := w21 && w58
  let w60 := w0 || w4
  let w61 := w60 || w5
  let w62 := w61 || w7
  let w63 := w22 && w62
  let w64 := w3 || w4
  let w65 := w64 || w6
  let w66 := w65 || w12
  let w67 := w23 && w66
  let w68 := w2 || w3
  let w69 := w68 || w5
  let w70 := w69 || w11
  let w71 := w24 && w70
  let w72 := w1 || w2
  let w73 := w72 || w4
  let w74 := w73 || w10
  let w75 := w25 && w74
  let w76 := w0 || w2
  let w77 := w13 || w14
  let w78 := w0 || w14
  let w79 := w13 || w2
  let w80 := w76 && w77
  let w81 := w80 && w78
  let w82 := w81 && w79
  let w83 := w28 || w31
  let w84 := w83 || w35
  let w85 := w84 || w39
  let w86 := w85 || w43
  let w87 := w86 || w47
  let w88 := w87 || w51
  let w89 := w88 || w55
  let w90 := w89 || w59
  let w91 := w90 || w63
  let w92 := w91 || w67
  let w93 := w92 || w71
  let w94 := w93 || w75
  let w95 := w94 || w82
  w95 && w95
def target (x : BitVec 26) : Bool :=
  (x.getLsbD 0 && x.getLsbD 13) ||
  (x.getLsbD 1 && x.getLsbD 13) ||
  (x.getLsbD 3 && x.getLsbD 13) ||
  (x.getLsbD 9 && x.getLsbD 13) ||
  (x.getLsbD 0 && x.getLsbD 14) ||
  (x.getLsbD 8 && x.getLsbD 14) ||
  (x.getLsbD 2 && x.getLsbD 14) ||
  (x.getLsbD 12 && x.getLsbD 14) ||
  (x.getLsbD 1 && x.getLsbD 15) ||
  (x.getLsbD 11 && x.getLsbD 15) ||
  (x.getLsbD 12 && x.getLsbD 15) ||
  (x.getLsbD 7 && x.getLsbD 15) ||
  (x.getLsbD 0 && x.getLsbD 16) ||
  (x.getLsbD 10 && x.getLsbD 16) ||
  (x.getLsbD 11 && x.getLsbD 16) ||
  (x.getLsbD 6 && x.getLsbD 16) ||
  (x.getLsbD 9 && x.getLsbD 17) ||
  (x.getLsbD 10 && x.getLsbD 17) ||
  (x.getLsbD 12 && x.getLsbD 17) ||
  (x.getLsbD 5 && x.getLsbD 17) ||
  (x.getLsbD 8 && x.getLsbD 18) ||
  (x.getLsbD 9 && x.getLsbD 18) ||
  (x.getLsbD 11 && x.getLsbD 18) ||
  (x.getLsbD 4 && x.getLsbD 18) ||
  (x.getLsbD 8 && x.getLsbD 19) ||
  (x.getLsbD 10 && x.getLsbD 19) ||
  (x.getLsbD 3 && x.getLsbD 19) ||
  (x.getLsbD 7 && x.getLsbD 19) ||
  (x.getLsbD 9 && x.getLsbD 20) ||
  (x.getLsbD 2 && x.getLsbD 20) ||
  (x.getLsbD 6 && x.getLsbD 20) ||
  (x.getLsbD 7 && x.getLsbD 20) ||
  (x.getLsbD 8 && x.getLsbD 21) ||
  (x.getLsbD 1 && x.getLsbD 21) ||
  (x.getLsbD 5 && x.getLsbD 21) ||
  (x.getLsbD 6 && x.getLsbD 21) ||
  (x.getLsbD 0 && x.getLsbD 22) ||
  (x.getLsbD 4 && x.getLsbD 22) ||
  (x.getLsbD 5 && x.getLsbD 22) ||
  (x.getLsbD 7 && x.getLsbD 22) ||
  (x.getLsbD 3 && x.getLsbD 23) ||
  (x.getLsbD 4 && x.getLsbD 23) ||
  (x.getLsbD 12 && x.getLsbD 23) ||
  (x.getLsbD 6 && x.getLsbD 23) ||
  (x.getLsbD 11 && x.getLsbD 24) ||
  (x.getLsbD 2 && x.getLsbD 24) ||
  (x.getLsbD 3 && x.getLsbD 24) ||
  (x.getLsbD 5 && x.getLsbD 24) ||
  (x.getLsbD 1 && x.getLsbD 25) ||
  (x.getLsbD 2 && x.getLsbD 25) ||
  (x.getLsbD 10 && x.getLsbD 25) ||
  (x.getLsbD 4 && x.getLsbD 25)
theorem ordinaryAll (x : BitVec 26) : ordinary x = target x := by
  unfold ordinary target
  bv_decide
theorem mixed65All (x : BitVec 26) : mixed65 x = target x := by
  unfold mixed65 target
  bv_decide
theorem overflowAll (x : BitVec 26) : overflow x = target x := by
  unfold overflow target
  bv_decide
end Controls18862
