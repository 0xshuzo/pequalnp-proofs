import Mathlib

namespace RingPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

def branch (p j r : Nat) (o a b : Bool) : Nat :=
  let d := 2048*2^r
  let selected := (p &&& flag r o) &&& flag (neighbor j r) a
  let base := if o then selected >>> d else selected
  let s := if b then base <<< d else base
  s <<< (128*extra j r o a b+(if b then cellWeight (20*r+j) else 0))

def choices (f : Bool → Nat) := f false ||| f true
def row (p j r : Nat) := (choices fun o => choices fun a => choices fun b => branch p j r o a b) &&& valid
def listPack (L : List Nat) (v : Nat) := L.foldr (fun s z => (v <<< (2048*s)) ||| z) 0
def badMask := (List.range 9).foldr (fun k z => ((2^31-1) <<< (32+128*k)) ||| z) 0
def flow (P : Nat) := (List.range 180).foldl (fun p z =>
    let j := z/9
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) P

def safe (L : List Nat) := (flow (listPack L 1) &&& listPack L badMask)=0
def group (i : Nat) : List Nat := (if i < 59 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then [511] else (if i < 2 then [0,255] else [1,383])) else (if i < 5 then (if i < 4 then [447] else [3,127]) else (if i < 6 then [5,191] else [9,223]))) else (if i < 10 then (if i < 8 then [16] else (if i < 9 then [239] else [7])) else (if i < 12 then (if i < 11 then [63] else [455]) else (if i < 13 then [15] else [448])))) else (if i < 21 then (if i < 17 then (if i < 15 then [31] else (if i < 16 then [480] else [479])) else (if i < 19 then (if i < 18 then [17,247] else [32,251]) else (if i < 20 then [33] else [253]))) else (if i < 25 then (if i < 23 then (if i < 22 then [11,497] else [13,19,21,25,35,37,41,49,67,69,73,81,96,97,131,133,137,145,160,161,192,193,259,261,265,273,288,289,320,321,384,385,449,481]) else (if i < 24 then [241] else [495])) else (if i < 27 then (if i < 26 then [64] else [319]) else (if i < 28 then [95] else [23,369]))))) else (if i < 44 then (if i < 36 then (if i < 32 then (if i < 30 then [27,433] else (if i < 31 then [29,39,43,45,51,53,57,71,75,77,83,85,89,99,101,105,113,135,139,141,147,149,153,163,165,169,177,195,197,201,209,224,225,263,267,269,275,277,281,291,293,297,305,323,325,329,337,352,353,387,389,393,401,416,417,465,503] else [507])) else (if i < 34 then (if i < 33 then [65,351] else [128,367]) else (if i < 35 then [129,375] else [256]))) else (if i < 40 then (if i < 38 then (if i < 37 then [379] else [111]) else (if i < 39 then [47] else [14,509])) else (if i < 42 then (if i < 41 then [2,4,8,22,26,28,38,42,44,50,52,56,70,74,76,82,84,88,98,100,104,112,134,138,140,146,148,152,162,164,168,176,194,196,200,208,257,262,266,268,274,276,280,290,292,296,304,322,324,328,336,381,386,388,392,400] else [415]) else (if i < 43 then [119] else [55])))) else (if i < 51 then (if i < 47 then (if i < 45 then [510] else (if i < 46 then [431] else [6])) else (if i < 49 then (if i < 48 then [123] else [59]) else (if i < 50 then [439] else [10,125]))) else (if i < 55 then (if i < 53 then (if i < 52 then [12] else [159]) else (if i < 54 then [61] else [443])) else (if i < 57 then (if i < 56 then [18] else [175]) else (if i < 58 then [79] else [445])))))) else (if i < 89 then (if i < 74 then (if i < 66 then (if i < 62 then (if i < 60 then [20] else (if i < 61 then [183] else [87,463])) else (if i < 64 then (if i < 63 then [91,471] else [93]) else (if i < 65 then [475] else [24,187]))) else (if i < 70 then (if i < 68 then (if i < 67 then [34,189] else [36,207]) else (if i < 69 then [40,215] else [48,219])) else (if i < 72 then (if i < 71 then [66,221] else [68]) else (if i < 73 then [231] else [103])))) else (if i < 81 then (if i < 77 then (if i < 75 then [477] else (if i < 76 then [72] else [235])) else (if i < 79 then (if i < 78 then [107] else [487]) else (if i < 80 then [80] else [237]))) else (if i < 85 then (if i < 83 then (if i < 82 then [109] else [491]) else (if i < 84 then [130] else [243])) else (if i < 87 then (if i < 86 then [115] else [493]) else (if i < 88 then [132] else [245]))))) else (if i < 104 then (if i < 96 then (if i < 92 then (if i < 90 then [117] else (if i < 91 then [499] else [136])) else (if i < 94 then (if i < 93 then [249] else [121,501]) else (if i < 95 then [143,505] else [151]))) else (if i < 100 then (if i < 98 then (if i < 97 then [144,287] else [258,303]) else (if i < 99 then [260,311] else [264])) else (if i < 102 then (if i < 101 then [315] else [155]) else (if i < 103 then [272] else [317])))) else (if i < 111 then (if i < 107 then (if i < 105 then [157] else (if i < 106 then [335] else [167,343])) else (if i < 109 then (if i < 108 then [171,347] else [173,349]) else (if i < 110 then [179,359] else [181,185,199,203,205,211,213,217,227,229,233,254,271,279,283,285,295,299,301,307,309,313,327,331,333,339,341,345,355,357,361,363,365,371,373,377,391,395,397,399,403,405,407,409,411,413,419,421,423,425,427,429,435,437,441,451,453,457,459,461,467,469,473,483,485,489]))) else (if i < 115 then (if i < 113 then (if i < 112 then [382] else [240,446]) else (if i < 114 then [368,478] else [432,494])) else (if i < 117 then (if i < 116 then [464,502] else [506]) else (if i < 118 then [30,508] else [46,54,58,60,62,78,86,90,92,94,102,106,108,110,114,116,118,120,122,124,126,142,150,154,156,158,166,170,172,174,178,180,182,184,186,188,190,198,202,204,206,210,212,214,216,218,220,222,226,228,230,232,234,236,238,242,244,246,248,250,252,270,278,282,284,286,294,298,300,302,306,308,310,312,314,316,318,326,330,332,334,338,340,342,344,346,348,350,354,356,358,360,362,364,366,370,372,374,376,378,380,390,394,396,398,402,404,406,408,410,412,414,418,420,422,424,426,428,430,434,436,438,440,442,444,450,452,454,456,458,460,462,466,468,470,472,474,476,482,484,486,488,490,492,496,498,500,504])))))))
theorem covers : ∀ i : Fin 512, ∃ k : Fin 119, i.val ∈ group k.val := by decide +kernel
instance (L : List Nat) : Decidable (safe L) := inferInstanceAs (Decidable (_ = _))
private theorem safe0 : safe (group 0) := by decide +kernel
private theorem safe1 : safe (group 1) := by decide +kernel
private theorem safe2 : safe (group 2) := by decide +kernel
private theorem safe3 : safe (group 3) := by decide +kernel
private theorem safe4 : safe (group 4) := by decide +kernel
private theorem safe5 : safe (group 5) := by decide +kernel
private theorem safe6 : safe (group 6) := by decide +kernel
private theorem safe7 : safe (group 7) := by decide +kernel
private theorem safe8 : safe (group 8) := by decide +kernel
private theorem safe9 : safe (group 9) := by decide +kernel
private theorem safe10 : safe (group 10) := by decide +kernel
private theorem safe11 : safe (group 11) := by decide +kernel
private theorem safe12 : safe (group 12) := by decide +kernel
private theorem safe13 : safe (group 13) := by decide +kernel
private theorem safe14 : safe (group 14) := by decide +kernel
private theorem safe15 : safe (group 15) := by decide +kernel
private theorem safe16 : safe (group 16) := by decide +kernel
private theorem safe17 : safe (group 17) := by decide +kernel
private theorem safe18 : safe (group 18) := by decide +kernel
private theorem safe19 : safe (group 19) := by decide +kernel
private theorem safe20 : safe (group 20) := by decide +kernel
private theorem safe21 : safe (group 21) := by decide +kernel
private theorem safe22 : safe (group 22) := by decide +kernel
private theorem safe23 : safe (group 23) := by decide +kernel
private theorem safe24 : safe (group 24) := by decide +kernel
private theorem safe25 : safe (group 25) := by decide +kernel
private theorem safe26 : safe (group 26) := by decide +kernel
private theorem safe27 : safe (group 27) := by decide +kernel
private theorem safe28 : safe (group 28) := by decide +kernel
private theorem safe29 : safe (group 29) := by decide +kernel
private theorem safe30 : safe (group 30) := by decide +kernel
private theorem safe31 : safe (group 31) := by decide +kernel
private theorem safe32 : safe (group 32) := by decide +kernel
private theorem safe33 : safe (group 33) := by decide +kernel
private theorem safe34 : safe (group 34) := by decide +kernel
private theorem safe35 : safe (group 35) := by decide +kernel
private theorem safe36 : safe (group 36) := by decide +kernel
private theorem safe37 : safe (group 37) := by decide +kernel
private theorem safe38 : safe (group 38) := by decide +kernel
private theorem safe39 : safe (group 39) := by decide +kernel
private theorem safe40 : safe (group 40) := by decide +kernel
private theorem safe41 : safe (group 41) := by decide +kernel
private theorem safe42 : safe (group 42) := by decide +kernel
private theorem safe43 : safe (group 43) := by decide +kernel
private theorem safe44 : safe (group 44) := by decide +kernel
private theorem safe45 : safe (group 45) := by decide +kernel
private theorem safe46 : safe (group 46) := by decide +kernel
private theorem safe47 : safe (group 47) := by decide +kernel
private theorem safe48 : safe (group 48) := by decide +kernel
private theorem safe49 : safe (group 49) := by decide +kernel
private theorem safe50 : safe (group 50) := by decide +kernel
private theorem safe51 : safe (group 51) := by decide +kernel
private theorem safe52 : safe (group 52) := by decide +kernel
private theorem safe53 : safe (group 53) := by decide +kernel
private theorem safe54 : safe (group 54) := by decide +kernel
private theorem safe55 : safe (group 55) := by decide +kernel
private theorem safe56 : safe (group 56) := by decide +kernel
private theorem safe57 : safe (group 57) := by decide +kernel
private theorem safe58 : safe (group 58) := by decide +kernel
private theorem safe59 : safe (group 59) := by decide +kernel
private theorem safe60 : safe (group 60) := by decide +kernel
private theorem safe61 : safe (group 61) := by decide +kernel
private theorem safe62 : safe (group 62) := by decide +kernel
private theorem safe63 : safe (group 63) := by decide +kernel
private theorem safe64 : safe (group 64) := by decide +kernel
private theorem safe65 : safe (group 65) := by decide +kernel
private theorem safe66 : safe (group 66) := by decide +kernel
private theorem safe67 : safe (group 67) := by decide +kernel
private theorem safe68 : safe (group 68) := by decide +kernel
private theorem safe69 : safe (group 69) := by decide +kernel
private theorem safe70 : safe (group 70) := by decide +kernel
private theorem safe71 : safe (group 71) := by decide +kernel
private theorem safe72 : safe (group 72) := by decide +kernel
private theorem safe73 : safe (group 73) := by decide +kernel
private theorem safe74 : safe (group 74) := by decide +kernel
private theorem safe75 : safe (group 75) := by decide +kernel
private theorem safe76 : safe (group 76) := by decide +kernel
private theorem safe77 : safe (group 77) := by decide +kernel
private theorem safe78 : safe (group 78) := by decide +kernel
private theorem safe79 : safe (group 79) := by decide +kernel
private theorem safe80 : safe (group 80) := by decide +kernel
private theorem safe81 : safe (group 81) := by decide +kernel
private theorem safe82 : safe (group 82) := by decide +kernel
private theorem safe83 : safe (group 83) := by decide +kernel
private theorem safe84 : safe (group 84) := by decide +kernel
private theorem safe85 : safe (group 85) := by decide +kernel
private theorem safe86 : safe (group 86) := by decide +kernel
private theorem safe87 : safe (group 87) := by decide +kernel
private theorem safe88 : safe (group 88) := by decide +kernel
private theorem safe89 : safe (group 89) := by decide +kernel
private theorem safe90 : safe (group 90) := by decide +kernel
private theorem safe91 : safe (group 91) := by decide +kernel
private theorem safe92 : safe (group 92) := by decide +kernel
private theorem safe93 : safe (group 93) := by decide +kernel
private theorem safe94 : safe (group 94) := by decide +kernel
private theorem safe95 : safe (group 95) := by decide +kernel
private theorem safe96 : safe (group 96) := by decide +kernel
private theorem safe97 : safe (group 97) := by decide +kernel
private theorem safe98 : safe (group 98) := by decide +kernel
private theorem safe99 : safe (group 99) := by decide +kernel
private theorem safe100 : safe (group 100) := by decide +kernel
private theorem safe101 : safe (group 101) := by decide +kernel
private theorem safe102 : safe (group 102) := by decide +kernel
private theorem safe103 : safe (group 103) := by decide +kernel
private theorem safe104 : safe (group 104) := by decide +kernel
private theorem safe105 : safe (group 105) := by decide +kernel
private theorem safe106 : safe (group 106) := by decide +kernel
private theorem safe107 : safe (group 107) := by decide +kernel
private theorem safe108 : safe (group 108) := by decide +kernel
private theorem safe109 : safe (group 109) := by decide +kernel
private theorem safe110 : safe (group 110) := by decide +kernel
private theorem safe111 : safe (group 111) := by decide +kernel
private theorem safe112 : safe (group 112) := by decide +kernel
private theorem safe113 : safe (group 113) := by decide +kernel
private theorem safe114 : safe (group 114) := by decide +kernel
private theorem safe115 : safe (group 115) := by decide +kernel
private theorem safe116 : safe (group 116) := by decide +kernel
private theorem safe117 : safe (group 117) := by decide +kernel
private theorem safe118 : safe (group 118) := by decide +kernel
theorem all_safe (k : Fin 119) : safe (group k.val) := by
  fin_cases k
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11
  · exact safe12
  · exact safe13
  · exact safe14
  · exact safe15
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe22
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27
  · exact safe28
  · exact safe29
  · exact safe30
  · exact safe31
  · exact safe32
  · exact safe33
  · exact safe34
  · exact safe35
  · exact safe36
  · exact safe37
  · exact safe38
  · exact safe39
  · exact safe40
  · exact safe41
  · exact safe42
  · exact safe43
  · exact safe44
  · exact safe45
  · exact safe46
  · exact safe47
  · exact safe48
  · exact safe49
  · exact safe50
  · exact safe51
  · exact safe52
  · exact safe53
  · exact safe54
  · exact safe55
  · exact safe56
  · exact safe57
  · exact safe58
  · exact safe59
  · exact safe60
  · exact safe61
  · exact safe62
  · exact safe63
  · exact safe64
  · exact safe65
  · exact safe66
  · exact safe67
  · exact safe68
  · exact safe69
  · exact safe70
  · exact safe71
  · exact safe72
  · exact safe73
  · exact safe74
  · exact safe75
  · exact safe76
  · exact safe77
  · exact safe78
  · exact safe79
  · exact safe80
  · exact safe81
  · exact safe82
  · exact safe83
  · exact safe84
  · exact safe85
  · exact safe86
  · exact safe87
  · exact safe88
  · exact safe89
  · exact safe90
  · exact safe91
  · exact safe92
  · exact safe93
  · exact safe94
  · exact safe95
  · exact safe96
  · exact safe97
  · exact safe98
  · exact safe99
  · exact safe100
  · exact safe101
  · exact safe102
  · exact safe103
  · exact safe104
  · exact safe105
  · exact safe106
  · exact safe107
  · exact safe108
  · exact safe109
  · exact safe110
  · exact safe111
  · exact safe112
  · exact safe113
  · exact safe114
  · exact safe115
  · exact safe116
  · exact safe117
  · exact safe118

end RingPacked
