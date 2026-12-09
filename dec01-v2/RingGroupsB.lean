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
def group (i : Nat) : List Nat := (if i < 6 then (if i < 3 then (if i < 1 then [510,511] else (if i < 2 then [0,1,2,4,8] else [254,255,382,383,446,447,478,479,494,495,502,503,506,507,508,509])) else (if i < 4 then [3,5,6,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,128,129,130,132,136,144,256,257,258,260,264,272] else (if i < 5 then [126,127,190,191,222,223,238,239,246,247,250,251,252,253,318,319,350,351,366,367,374,375,378,379,380,381,414,415,430,431,438,439,442,443,444,445,462,463,470,471,474,475,476,477,486,487,490,491,492,493,498,499,500,501,504,505] else [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,96,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,160,161,162,164,168,176,192,193,194,196,200,208,259,261,262,265,266,268,273,274,276,280,288,289,290,292,296,304,320,321,322,324,328,336,384,385,386,388,392,400]))) else (if i < 9 then (if i < 7 then [62,63,94,95,110,111,118,119,122,123,124,125,158,159,174,175,182,183,186,187,188,189,206,207,214,215,218,219,220,221,230,231,234,235,236,237,242,243,244,245,248,249,286,287,302,303,310,311,314,315,316,317,334,335,342,343,346,347,348,349,358,359,362,363,364,365,370,371,372,373,376,377,398,399,406,407,410,411,412,413,422,423,426,427,428,429,434,435,436,437,440,441,454,458,459,460,461,466,467,468,469,472,473,482,483,484,485,488,489] else (if i < 8 then [455,496,497] else [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,224,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,352,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,416,417,418,420,424,432,450,452,456,464])) else (if i < 10 then [448,449] else (if i < 11 then [31,47,55,59,61,79,87,91,93,103,107,109,115,117,121,143,151,155,157,167,171,173,179,181,185,199,203,205,211,213,217,227,229,233,271,279,283,285,295,299,301,307,309,313,327,331,333,339,341,345,355,357,361,391,395,397,403,405,409,419,421,425,451,453,457] else [241,369,433,465,480,481]))))
theorem covers : ∀ i : Fin 512, ∃ k : Fin 12, i.val ∈ group k.val := by decide +kernel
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
theorem all_safe (k : Fin 12) : safe (group k.val) := by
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

end RingPacked
