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
theorem yes22 : safe (group 22) := by decide +kernel
end RingPacked
