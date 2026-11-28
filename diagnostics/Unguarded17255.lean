import Mathlib
import PEqualNP.Defs
namespace CleanJoint17255
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.TopForm
abbrev Vertex := Fin 11
abbrev EdgeRow := Fin 16
abbrev graph := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def edgeRow : EdgeRow → Vertex × Vertex := ![(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def unpack (m : BitVec 16) : Finset EdgeRow := Finset.univ.filter fun e => m.getLsbD e.val = true
def bits (m : Nat) (v:Vertex) := m.testBit v.val
def neg : Fin 7 → Fin 4 → Vertex → Bool := ![![bits 177,bits 596,bits 1408,bits 1546],![bits 113,bits 389,bits 540,bits 1186],![bits 71,bits 540,bits 1066,bits 1408],![bits 57,bits 325,bits 1186,bits 1546],![bits 43,bits 113,bits 540,bits 582],![bits 99,bits 325,bits 1186,bits 1408],![bits 149,bits 389,bits 582,bits 1066]]
def pr : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def opts : Fin 7 → Fin 6 → BitVec 16 := ![![42990,63741,46456,3295,56731,16247],![60143,63406,52729,15998,64453,46411],![65466,57229,53205,62923,15455,64375],![64175,64889,62968,52165,24468,46975],![65467,63466,63406,63406,63466,65467],![64487,53245,52213,52165,53213,64503],![65279,45050,64841,12278,64325,55183]]
set_option maxHeartbeats 0 in
theorem allOff : ∀ g i, graphFun graph ∅ (neg g i)=false := by decide +kernel

theorem indexPair : ∀ i j : Fin 4, i<j → ∃ k, pr k=(i,j) := by decide +kernel

set_option maxHeartbeats 0 in
theorem optionsCorrect : ∀ g k r, (let x := (edgeRow r).1; let y := (edgeRow r).2;
  ¬ ((neg g (pr k).1 x = true ∨ neg g (pr k).2 x = true) ∧
      (neg g (pr k).1 y = true ∨ neg g (pr k).2 y = true))) → r ∈ unpack (opts g k) := by
  decide +kernel

theorem prune {X : Finset EdgeRow} {p q r : BitVec 16}
    (hp : X ⊆ unpack p) (hq : X ⊆ unpack q)
    (mask : (p &&& q) &&& r = (p &&& q)) : X ⊆ unpack r := by
  intro i hi
  have a := (Finset.mem_filter.mp (hp hi)).2
  have b := (Finset.mem_filter.mp (hq hi)).2
  have h := congrArg (fun m : BitVec 16 => m.getLsbD i.val) mask
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa only [BitVec.getLsbD_and,a,b,Bool.true_and] using h
def env1 : Fin 6 → BitVec 16 := opts 0
def data2 : Array (BitVec 16) := #[42926,59629,15990,52633,63685,41710,51449,54666,14118,61612,14460,15173,10855,9838,55681,51339,38155,46376,13635,41924,46408,42314,2255,3289,3166,34280,3441,34168,13432,7194,45129,1099]
def env2 (i : Fin 32) := data2[i.val]!
def idx2 : Array (Fin 32) := #[5,0,25,13,19,21,1,9,6,10,4,30,1,17,27,28,20,20,22,0,23,24,1,31,15,7,3,29,14,16,12,8,26,2,11,18]
def next2 (i : Fin 6) (k : Fin 6) := idx2[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step2 : ∀ i k, (env1 i &&& opts 1 k) &&& env2 (next2 i k) = (env1 i &&& opts 1 k) := by decide +kernel
def data3 : Array (BitVec 16) := #[14966,42922,15922,63557,15446,59493,10855,15173,52617,54666,52625,52632,14428,3166,41574,51313,55429,51341,59560,61608,51384,61633,51397,57545,51409,38155,14114,41766,13094,46376,13635,46408,42314,55681,34700,7194,61476,14392,13368,10317,9294,2127,3668,3161,13400,63616,51338,49291,53388,41162,3281,45129,34104,41796,3409,2417,33732,34248,51203,7684,203,1225,5892,3376,34128,33136,1099,41408]
def env3 (i : Fin 68) := data3[i.val]!
def idx3 : Array (Fin 68) := #[1,34,34,1,40,27,18,17,22,23,39,5,2,59,42,4,4,0,11,8,10,8,43,10,45,16,22,21,3,3,1,34,56,49,40,14,20,8,24,23,43,15,9,9,8,9,9,9,26,62,34,26,4,28,19,48,16,19,12,36,37,12,0,12,12,0,7,7,7,7,3,7,0,6,6,6,6,6,1,34,42,32,40,0,33,33,8,33,3,33,46,8,8,47,41,58,9,25,8,25,25,25,29,9,1,29,29,29,26,25,30,30,30,30,1,34,56,67,0,53,29,9,31,31,31,31,1,1,31,32,32,32,46,17,22,60,41,6,11,8,50,61,43,15,13,13,4,13,13,0,1,1,57,57,13,65,63,8,54,30,43,55,52,1,64,31,13,65,38,9,4,31,44,0,35,35,2,9,35,0,19,25,3,51,51,3,1,8,30,66,66,6]
def next3 (i : Fin 32) (k : Fin 6) := idx3[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step3 : ∀ i k, (env2 i &&& opts 2 k) &&& env3 (next3 i k) = (env2 i &&& opts 2 k) := by decide +kernel
def data4 : Array (BitVec 16) := #[12918,42794,63493,59429,63553,59489,51313,55429,51341,59560,61608,51397,14886,10791,41574,8807,41642,41766,13094,13125,13398,52489,38155,52497,52504,46376,13635,46408,42314,54664,50584,42408,13874,14114,61476,51256,14392,45125,57417,14424,12380,41061,14448,61569,53386,53388,57481,51338,49291,49336,61632,57544,55553,14657,2417,51585,14853,63616,2885,41796,33732,15408,13368,9294,15440,3161,13400,1118,34104,3409,19856,34248,45129,34572,14348,2063,10313,8269,79,49360,33136,22912,10253,41408,6676,33420,6916,7188,7192,5146,1099,3376,34128,7684,7696,3604,51203,1620,5892,1924,6154,1232]
def env4 (i : Fin 102) := data4[i.val]!
def idx4 : Array (Fin 102) := #[12,42,0,58,84,0,16,1,31,60,99,1,12,61,32,12,94,32,2,4,4,11,2,37,12,64,20,11,87,20,3,5,5,11,2,41,13,5,0,58,12,15,56,53,19,58,86,19,8,21,29,55,70,21,44,29,29,29,29,22,7,23,30,55,70,23,8,24,30,55,70,24,74,39,39,11,84,40,75,65,65,11,87,67,14,5,5,14,0,14,3,6,6,4,6,6,7,2,7,7,7,2,8,8,8,7,7,8,9,9,9,7,7,1,10,10,10,7,7,10,9,35,49,7,70,35,43,4,50,11,7,4,7,4,11,11,7,11,46,38,51,11,7,38,7,6,79,11,70,6,22,22,22,21,22,22,0,25,25,1,33,33,14,1,1,17,17,17,0,18,18,17,18,18,10,25,25,1,22,25,26,26,26,19,22,26,10,27,27,27,22,27,1,27,27,27,1,28,7,52,29,55,81,22,85,1,29,60,99,73,100,88,62,2,61,89,34,10,10,2,2,34,36,36,36,2,36,36,10,62,62,0,20,62,82,76,27,11,2,77,63,27,27,0,20,63,75,65,27,11,2,78,12,64,20,58,95,97,8,65,65,4,23,65,10,66,66,0,20,66,57,2,10,7,7,2,47,8,8,7,7,1,48,8,8,7,7,22,45,10,10,7,7,45,16,27,51,11,7,28,7,65,101,11,70,65,72,72,27,4,0,72,1,68,68,1,23,68,14,27,27,59,17,59,2,69,69,53,23,69,3,54,54,53,23,54,60,27,60,60,60,59,8,27,71,60,29,27,96,2,2,2,2,22,12,61,20,12,93,93,48,38,51,11,7,78,8,65,71,11,29,65,0,22,22,17,98,98,3,91,68,21,23,68,1,92,92,27,23,92,1,80,80,27,23,80,22,65,27,4,1,90,9,27,83,60,29,27]
def next4 (i : Fin 68) (k : Fin 6) := idx4[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step4 : ∀ i k, (env3 i &&& opts 3 k) &&& env4 (next4 i k) = (env3 i &&& opts 3 k) := by decide +kernel
def data5 : Array (BitVec 16) := #[42794,13874,59560,61608,41642,52489,38155,52497,52504,14114,41766,13094,46376,46408,42314,54664,50584,42408,63489,59425,14882,10787,61476,51249,15408,51256,14392,13368,12898,41570,55425,61569,63616,51337,53386,53388,57481,51338,49291,49336,61632,57544,13571,55553,34572,34104,13634,51585,19856,34248,14849,13318,9230,3097,7192,5146,51203,57440,33420,13057,14593,2353,3376,13120,41792,7696,33668,22912,1924,45065,33728,41408,5892,12300,2059,6154,2817,33120,10249,6912,1600]
def env5 (i : Fin 81) := data5[i.val]!
def idx5 : Array (Fin 81) := #[1,28,11,11,28,1,0,0,0,0,0,0,18,3,22,22,3,18,19,2,22,22,2,19,18,40,3,3,40,18,19,57,2,2,57,19,23,57,2,2,57,23,30,3,35,35,3,30,33,2,35,35,2,33,2,2,2,2,2,2,3,3,3,3,3,3,30,40,35,35,40,30,20,1,11,11,1,20,21,0,10,10,0,21,0,29,10,10,29,0,21,28,10,10,28,21,4,4,4,4,4,4,0,0,10,10,0,0,9,9,11,11,9,9,59,63,11,11,63,59,1,46,51,51,46,1,5,5,5,5,5,5,6,6,6,6,6,6,7,5,5,5,5,7,8,5,5,5,5,8,12,12,12,12,12,12,42,46,9,9,46,42,12,13,12,12,13,12,0,14,0,0,14,0,15,15,15,15,15,15,16,15,15,15,15,16,17,17,17,17,17,17,1,1,1,1,1,1,9,9,9,9,9,9,3,3,22,22,3,3,25,2,2,2,2,25,26,3,3,3,3,26,18,13,22,22,13,18,36,41,2,2,41,36,26,13,3,3,13,26,26,13,73,73,13,26,19,29,10,10,29,19,24,28,1,1,28,24,31,3,3,3,3,31,34,34,34,34,34,34,3,3,35,35,3,3,36,2,2,2,2,36,37,34,34,34,34,37,38,34,34,34,34,38,39,2,2,2,2,39,3,40,3,3,40,3,2,41,2,2,41,2,43,15,15,15,15,43,60,13,9,9,13,60,61,77,0,0,77,61,47,15,15,15,15,47,50,1,11,11,1,50,32,3,3,3,3,32,76,63,10,10,63,76,0,64,10,10,64,0,66,70,66,66,70,66,24,1,1,1,1,24,27,12,12,12,12,27,0,14,52,52,14,0,24,13,1,1,13,24,53,13,0,0,13,53,27,13,12,12,13,27,55,14,52,52,14,55,45,0,0,0,0,45,7,13,0,0,13,7,48,15,15,15,15,48,15,49,15,15,49,15,69,13,3,3,13,69,0,0,44,44,0,0,26,3,73,73,3,26,74,0,52,52,0,74,78,13,0,0,13,78,36,13,52,52,13,36,6,14,52,52,14,6,16,40,2,2,40,16,45,77,0,0,77,45,67,15,15,15,15,67,78,0,52,52,0,78,17,71,17,17,71,17,65,1,11,11,1,65,4,4,58,58,4,4,79,9,11,11,9,79,24,1,51,51,1,24,54,6,6,6,6,54,55,6,6,6,6,55,6,14,0,0,14,6,62,0,0,0,0,62,7,13,0,0,13,7,65,1,72,72,1,65,65,1,1,1,1,65,65,0,44,44,0,65,56,34,34,34,34,56,1,80,44,44,80,1,9,9,72,72,9,9,68,68,68,68,68,68,75,6,6,6,6,75,16,49,15,15,49,16]
def next5 (i : Fin 102) (k : Fin 6) := idx5[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step5 : ∀ i k, (env4 i &&& opts 4 k) &&& env5 (next5 i k) = (env4 i &&& opts 4 k) := by decide +kernel
def data6 : Array (BitVec 16) := #[52489,52497,52504,41766,13094,50584,63489,59425,10787,61476,14882,12850,51249,51256,12898,41570,55425,61569,63616,51337,59552,61600,41634,51368,49336,61632,34572,34600,34104,51585,19856,34216,34248,55553,14849,3097,14384,51203,57440,53380,49292,33420,49283,13057,33448,49352,14593,51330,37123,12547,53378,45344,2353,3376,45376,41282,12610,13120,41792,53632,33668,22912,1924,41376,33728,41408,1584,3600,2817,33120,6672,6912,1600]
def env6 (i : Fin 73) := data6[i.val]!
def idx6 : Array (Fin 73) := #[3,27,3,3,26,3,4,66,11,3,66,11,20,23,20,16,19,20,21,23,20,5,5,21,22,44,22,22,41,22,0,0,0,0,0,0,48,0,0,0,0,48,0,1,1,0,1,1,0,2,1,0,2,1,4,27,3,3,26,4,3,3,3,3,3,3,4,3,3,3,3,4,51,27,3,0,0,51,54,32,32,32,32,54,55,32,32,32,32,55,59,5,5,5,5,59,5,5,5,5,5,5,63,31,31,5,5,63,6,0,0,0,0,6,7,7,7,0,0,7,10,8,8,8,8,10,8,8,8,8,8,8,9,9,9,9,9,9,7,12,12,0,1,12,10,53,12,0,1,36,7,13,12,0,2,12,10,13,12,0,2,36,4,28,11,0,2,11,14,14,14,14,14,14,15,15,15,15,15,15,16,16,16,16,16,16,17,16,16,16,16,17,18,16,16,16,16,18,16,19,16,16,19,16,50,5,5,5,5,50,39,40,39,39,40,39,17,19,16,16,19,17,47,19,16,16,19,47,42,19,16,16,19,42,20,24,24,5,5,24,25,25,25,25,25,25,25,45,25,25,45,25,49,0,0,0,0,49,33,0,0,0,0,33,3,26,3,3,26,3,3,28,28,0,2,28,56,32,32,32,32,56,29,29,29,29,29,29,29,30,30,29,30,30,32,32,32,32,32,32,34,8,8,8,8,34,4,26,3,3,26,4,3,26,3,3,26,3,0,35,1,0,35,1,6,2,1,0,2,36,4,2,1,0,2,11,37,0,0,0,0,37,38,38,38,25,25,38,41,41,41,41,41,41,43,43,43,43,43,43,46,0,0,0,0,46,52,52,52,0,1,52,52,53,52,0,1,52,57,57,57,57,57,57,58,58,58,58,58,58,10,67,67,8,67,70,60,60,60,60,60,60,61,29,29,29,29,61,60,62,60,60,62,60,6,0,0,0,0,6,64,64,64,64,64,64,65,32,32,32,32,65,4,26,3,3,26,4,4,26,3,3,26,4,8,0,0,0,0,8,10,0,0,0,0,10,68,68,68,68,68,68,69,69,69,32,32,69,6,0,0,0,0,6,71,68,68,68,68,71,14,72,14,14,72,14]
def next6 (i : Fin 81) (k : Fin 6) := idx6[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step6 : ∀ i k, (env5 i &&& opts 5 k) &&& env6 (next6 i k) = (env5 i &&& opts 5 k) := by decide +kernel
def data7 : Array (BitVec 16) := #[52489,63489,52241,52248,59425,10787,61476,41510,12838,14882,51249,12850,51256,12898,41570,55425,61569,63616,51337,50328,59552,61600,41634,51368,49336,61632,34572,36120,41762,8998,34600,34104,50568,34200,34216,34248,55553,3097,14384,51203,57440,53632,19600,49292,33420,49283,13057,33448,13060,49352,14593,51330,41732,33542,4870,53378,53380,3376,45376,41282,41792,49537,33668,3472,37123,41376,33728,41408,1924,14849,13120,3600,1584,6672,2817,33120,35200,12291,6912,1600]
def env7 (i : Fin 80) := data7[i.val]!
def idx7 : Array (Fin 80) := #[0,0,0,0,0,0,2,27,0,27,0,0,3,27,0,27,0,0,7,28,28,29,52,53,8,28,46,29,48,54,19,33,0,33,0,32,1,1,1,1,1,1,4,4,1,4,1,0,5,5,1,5,5,5,6,4,1,6,6,6,9,5,1,5,9,8,11,11,1,11,8,8,10,10,0,10,0,0,12,12,0,10,0,0,13,13,13,13,13,8,14,14,14,13,14,7,15,15,1,15,1,15,16,16,1,16,1,15,17,17,1,17,1,15,18,18,0,15,0,18,20,20,1,20,1,15,21,20,1,20,1,15,22,22,1,22,7,22,23,23,0,20,0,18,24,24,0,24,0,18,25,25,25,25,25,15,26,26,0,26,26,26,30,30,0,30,26,26,31,31,0,31,0,0,15,76,0,63,0,61,42,63,0,63,0,32,34,34,0,34,0,32,35,35,35,35,35,32,1,0,36,0,36,36,69,5,1,5,69,46,37,3,0,2,0,0,38,38,1,38,1,1,39,39,0,5,0,39,40,14,25,13,25,0,56,15,1,43,6,56,43,18,0,43,6,43,44,44,0,44,7,44,45,22,0,22,0,45,46,28,46,28,46,46,47,47,0,22,7,44,49,35,49,25,25,18,1,50,50,50,50,36,51,51,0,51,0,45,64,28,36,28,36,64,77,28,46,28,46,64,55,22,1,22,1,55,6,28,58,28,58,36,10,57,0,57,0,0,57,57,0,57,0,0,25,58,58,58,58,36,14,59,58,59,58,28,13,59,58,59,58,54,13,60,58,60,70,46,14,60,58,60,60,26,15,32,36,32,36,41,44,62,0,62,26,62,15,63,36,63,36,41,68,68,0,68,26,68,20,65,28,65,28,32,66,66,35,66,60,62,25,67,58,67,58,32,72,72,0,72,5,26,71,71,0,71,5,26,5,74,0,74,74,46,14,75,35,75,35,0,73,71,1,71,9,8,9,74,36,74,78,46,79,79,35,79,13,26]
def next7 (i : Fin 73) (k : Fin 6) := idx7[i.val*6+k.val]!
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem step7 : ∀ i k, (env6 i &&& opts 6 k) &&& env7 (next7 i k) = (env6 i &&& opts 6 k) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem small : ∀ i, (unpack (env7 i)).card ≤ 6 ∨ env7 i = 52489 := by decide +kernel
theorem chart_bound (X : Finset EdgeRow) (adm : ∀ g, ∃ k, X ⊆ unpack (opts g k)) : X.card ≤ 6 ∨ X ⊆ unpack 52489 := by
  obtain ⟨k0,g0⟩ := adm 0
  obtain ⟨k1,g1⟩ := adm 1
  obtain ⟨k2,g2⟩ := adm 2
  obtain ⟨k3,g3⟩ := adm 3
  obtain ⟨k4,g4⟩ := adm 4
  obtain ⟨k5,g5⟩ := adm 5
  obtain ⟨k6,g6⟩ := adm 6
  have h1 : X ⊆ unpack (env1 k0) := g0
  have h2 := prune h1 g1 (step2 _ k1)
  have h3 := prune h2 g2 (step3 _ k2)
  have h4 := prune h3 g3 (step4 _ k3)
  have h5 := prune h4 g4 (step5 _ k4)
  have h6 := prune h5 g5 (step6 _ k5)
  have h7 := prune h6 g6 (step7 _ k6)
  rcases small (next7 (next6 (next5 (next4 (next3 (next2 k0 k1) k2) k3) k4) k5) k6) with sm|eq
  · exact Or.inl ((Finset.card_le_card h7).trans sm)
  · exact Or.inr (eq ▸ h7)
theorem three_clause_bound (A : Fin 3 → Finset Vertex) (X : Finset EdgeRow)
    (edges : ∀ e∈X, ∀ k, ∃ v∈A k, v=(edgeRow e).1 ∨ v=(edgeRow e).2)
    (clean : ∀ x : Vertex → Bool, (∀ k, ∃ v∈A k, x v=true) → graphFun graph ∅ x=true) :
    X.card ≤ 6 ∨ X ⊆ unpack 52489 := by
  classical
  apply chart_bound
  intro g
  have misses (i : Fin 4) : ∃ k, ∀ v∈A k, neg g i v ≠ true := by
    by_contra! h
    have h1 := clean (neg g i) h
    rw [allOff] at h1
    contradiction
  choose color off using misses
  have bad : ¬Function.Injective color := by
    intro hinj
    have h := Fintype.card_le_of_injective color hinj
    simp at h
  unfold Function.Injective at bad
  push_neg at bad
  obtain ⟨i,j,same,neq⟩ := bad
  have solve (i j : Fin 4) (ord : i<j) (same : color i=color j) :
      ∃ k, X ⊆ unpack (opts g k) := by
    obtain ⟨k,hk⟩ := indexPair i j ord
    refine ⟨k,fun r hr => optionsCorrect g k r ?_⟩
    dsimp only
    rw [hk]
    intro blocked
    obtain ⟨v,hv,hv'⟩ := edges r hr (color i)
    have hvi := off i v hv
    have hvj := off j v (same ▸ hv)
    rcases hv' with rfl | rfl
    · exact blocked.1.elim hvi hvj
    · exact blocked.2.elim hvi hvj
  rcases lt_or_gt_of_ne neq with h | h
  · exact solve i j h same
  · exact solve j i h same.symm

end CleanJoint17255

namespace PEqualNP.Outside.ComparableJoint17255


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm
lemma J1{α}[DecidableEq α]{s t u:Finset α}{x:α}(h:x∈(s\t)∩u):x∈s:=(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
lemma J2{α}[DecidableEq α]{s t u:Finset α}{x:α}(h:x∈(s\t)∩u):x∉t:=(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2
lemma I1{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s∩t):x∈s:=(Finset.mem_inter.mp h).1
lemma I2{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s∩t):x∈t:=(Finset.mem_inter.mp h).2
lemma Im{α}[DecidableEq α]{s t:Finset α}{x:α}(a:x∈s)(b:x∈t):x∈s∩t:=Finset.mem_inter.mpr ⟨a,b⟩
lemma D1{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s\t):x∈s:=(Finset.mem_sdiff.mp h).1
lemma D2{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s\t):x∉t:=(Finset.mem_sdiff.mp h).2
lemma Dm{α}[DecidableEq α]{s t:Finset α}{x:α}(a:x∈s)(b:x∉t):x∈s\t:=Finset.mem_sdiff.mpr ⟨a,b⟩
lemma Imp{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s∧x∈t):x∈s∩t:=Finset.mem_inter.mpr h
lemma Ip{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s∩t):x∈s∧x∈t:=Finset.mem_inter.mp h
lemma Dp{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s\t):x∈s∧x∉t:=Finset.mem_sdiff.mp h
lemma Fk{α}{s:Finset α}{p:α→Prop}[DecidablePred p]{x:α}(a:x∈s)(b:p x):x∈s.filter p:=Finset.mem_filter.mpr ⟨a,b⟩
lemma Fm{α}{s:Finset α}{p:α→Prop}[DecidablePred p]{x:α}(h:x∈s∧p x):x∈s.filter p:=Finset.mem_filter.mpr h
lemma Fp{α}{s:Finset α}{p:α→Prop}[DecidablePred p]{x:α}(h:x∈s.filter p):x∈s∧p x:=Finset.mem_filter.mp h
lemma Sp{α}{a b:α}(h:a∈({b}:Finset α)):a=b:=Finset.mem_singleton.mp h
lemma Sm{α}{a b:α}(h:a=b):a∈({b}:Finset α):=Finset.mem_singleton.mpr h
lemma Ss{α}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma N0{α}{x:α}(h:x∈(∅:Finset α)):False:=Finset.notMem_empty x h
lemma Ns{α}{a b:α}(h:a≠b):a∉({b}:Finset α):=Finset.notMem_singleton.mpr h
lemma Ul{α}[DecidableEq α]{s:Finset α}(t:Finset α){x:α}(h:x∈s):x∈s∪t:=Finset.mem_union_left t h
lemma Ur{α}[DecidableEq α](s:Finset α){t:Finset α}{x:α}(h:x∈t):x∈s∪t:=Finset.mem_union_right s h
lemma Up{α}[DecidableEq α]{s t:Finset α}{x:α}(h:x∈s∪t):x∈s∨x∈t:=Finset.mem_union.mp h
lemma Uv{α}[Fintype α](x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma Fs{α}(p:α→Prop)[DecidablePred p](s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
lemma Cl{α}{s t:Finset α}(h:s⊆t):s.card<=t.card:=Finset.card_le_card h
lemma Ir{α}[DecidableEq α]{s t:Finset α}:s∩t⊆t:=Finset.inter_subset_right
lemma Il{α}[DecidableEq α]{s t:Finset α}:s∩t⊆s:=Finset.inter_subset_left
lemma Ds{α}[DecidableEq α]{s t:Finset α}:s\t⊆s:=Finset.sdiff_subset
lemma Sr{α}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma Cs{α}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma Ee{α}{s:Finset α}:s=∅↔∀x,x∉s:=Finset.eq_empty_iff_forall_notMem
lemma Eo{α}(s:Finset α):s=∅∨s.Nonempty:=s.eq_empty_or_nonempty
lemma Kc{α}{a:α}{l:List α}:a∈a::l:=List.mem_cons_self ..
lemma Km{α}(a:α){b:α}{l:List α}(h:b∈l):b∈a::l:=List.mem_cons_of_mem a h
lemma K2{α}{a b:α}{l:List α}:b∈a::b::l:=List.mem_cons_of_mem _ (List.mem_cons_self ..)
lemma Kp{α}{a b:α}{l:List α}(h:a∈b::l):a=b∨a∈l:=List.mem_cons.mp h
lemma Ks{α}(a:α):a∈[a]:=List.mem_singleton_self a
lemma Kl{α}{a b:α}:a∈[b]↔a=b:=List.mem_singleton
lemma Kal{α}{a:α}{l₁:List α}(l₂:List α)(h:a∈l₁):a∈l₁++l₂:=List.mem_append_left l₂ h
lemma Kar{α}{a:α}(l₁:List α){l₂:List α}(h:a∈l₂):a∈l₁++l₂:=List.mem_append_right l₁ h
lemma Kap{α}{a:α}{l₁ l₂:List α}(h:a∈l₁++l₂):a∈l₁∨a∈l₂:=List.mem_append.mp h
lemma Eg{V:Type*}[Fintype V]{G:SimpleGraph V}[DecidableRel G.Adj]{e:Sym2 V}(h:e∈G.edgeFinset):e∈G.edgeSet:=SimpleGraph.mem_edgeFinset.mp h
lemma Sw{α}{a b:α}:s(a,b)=s(b,a):=Sym2.eq_swap
lemma Sy2{α}{a b c d:α}(h:s(a,b)=s(c,d)):(a=c∧b=d)∨(a=d∧b=c):=Sym2.eq_iff.mp h
lemma Ql{a b:Prop}(h:a):a∨b:=Or.inl h
lemma Qr{a b:Prop}(h:b):a∨b:=Or.inr h
lemma Bf{α}[DecidableEq α]{a b:α}(h:a≠b):(a==b)=false:=beq_false_of_ne h
lemma Za{α}{l:List α}{p:α→Bool}(h:l.all p=true):∀x∈l,p x=true:=List.all_eq_true.mp h
lemma Nem{α}{s:Finset α}(h:s≠∅):s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr h
lemma Nep{α}{s:Finset α}(h:s.Nonempty):s≠∅:=Finset.nonempty_iff_ne_empty.mp h
lemma Ism{α}[DecidableEq α]{a:α}{s t:Finset α}(h:a∈t∧s⊆t):insert a s⊆t:=Finset.insert_subset_iff.mpr h
lemma Nsp{α}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈insert b s):a=b∨a∈s:=Finset.mem_insert.mp h
lemma Mi{α β}[DecidableEq β]{f:α→β}{s:Finset α}{b:β}(h:∃a∈s,f a=b):b∈s.image f:=Finset.mem_image.mpr h
lemma Mbu{α β}[DecidableEq β]{s:Finset α}{t:α→Finset β}{b:β}(h:∃a∈s,b∈t a):b∈s.biUnion t:=Finset.mem_biUnion.mpr h
lemma Cp{α}[DecidableEq α]{a b:α}(h:a≠b):({a,b}:Finset α).card=2:=Finset.card_pair h
lemma Ci{α β}[DecidableEq β]{f:α→β}{s:Finset α}:(s.image f).card<=s.card:=Finset.card_image_le
lemma Cu{α}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma Cns{α}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma Nss{α}{s t:Finset α}(h:¬s⊆t):∃x∈s,x∉t:=Finset.not_subset.mp h
lemma Cpr{α}{s:Finset α}(h:s.Nonempty):0<s.card:=Finset.card_pos.mpr h
lemma Bup{α β}[DecidableEq β]{s:Finset α}{t:α→Finset β}{b:β}(h:b∈s.biUnion t):∃a∈s,b∈t a:=Finset.mem_biUnion.mp h
lemma Us2{α}[DecidableEq α]{s t u:Finset α}(h1:s⊆u)(h2:t⊆u):s∪t⊆u:=Finset.union_subset h1 h2
lemma Mip{α β}[DecidableEq β]{f:α→β}{s:Finset α}{b:β}(h:b∈s.image f):∃a∈s,f a=b:=Finset.mem_image.mp h
lemma Sls{ι α}[AddCommMonoid α][PartialOrder α][IsOrderedAddMonoid α]{s:Finset ι}{f g:ι→α}(h:∀i∈s,f i<=g i):∑i∈s,f i<=∑i∈s,g i:=Finset.sum_le_sum h
lemma Mtf{α}[DecidableEq α]{l:List α}{a:α}(h:a∈l):a∈l.toFinset:=List.mem_toFinset.mpr h
lemma Nlt{a b:ℕ}(h:a<b):a≠b:=Nat.ne_of_lt h
lemma Lmc{α β}{f:α→β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=List.map_cons
lemma Lsc{α}[AddMonoid α]{a:α}{l:List α}:(a::l).sum=a+l.sum:=List.sum_cons
lemma Lmn{α β}{f:α→β}:([] : List α).map f=[]:=List.map_nil
lemma Lsn{α}[AddMonoid α]:([] : List α).sum=0:=List.sum_nil
lemma LqA{α β}{f:α→β}{l₁ l₂:List α}:(l₁++l₂).map f=l₁.map f++l₂.map f:=List.map_append
lemma LqS{α}[AddMonoid α]{l₁ l₂:List α}:(l₁++l₂).sum=l₁.sum+l₂.sum:=List.sum_append
lemma Cud{α}[DecidableEq α]{s t:Finset α}(h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
lemma Nne{α}:¬(∅:Finset α).Nonempty:=Finset.not_nonempty_empty
lemma Bub{α β}[DecidableEq β]{s₁ s₂:Finset α}(t:α→Finset β)(h:s₁⊆s₂):s₁.biUnion t⊆s₂.biUnion t:=Finset.biUnion_subset_biUnion_of_subset_left t h
lemma Csd{α}[DecidableEq α]{s t:Finset α}(h:s⊆t):(t\s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
lemma Cui{α}[DecidableEq α](s t:Finset α):(s∪t).card+(s∩t).card=s.card+t.card:=Finset.card_union_add_card_inter s t
lemma Ceo{α}[DecidableEq α]{a:α}{s:Finset α}(h:a∈s):(s.erase a).card+1=s.card:=Finset.card_erase_add_one h
lemma Sul{α}[DecidableEq α]{s t:Finset α}:s⊆s∪t:=Finset.subset_union_left
lemma Sur{α}[DecidableEq α]{s t:Finset α}:t⊆s∪t:=Finset.subset_union_right
lemma Sbu{α β}[DecidableEq β]{a:α}{t:α→Finset β}:({a}:Finset α).biUnion t=t a:=Finset.singleton_biUnion
lemma Cil{α}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma Lgd{α}(l:List α)(i:ℕ)(d:α):l.getD i d=(l[i]?).getD d:=List.getD_eq_getElem?_getD
lemma Rr{α}{r:α→α→Prop}{a:α}:Relation.ReflTransGen r a a:=Relation.ReflTransGen.refl
lemma A2l{a b:ℕ}(h:a<=b)(c:ℕ):c+a<=c+b:=Nat.add_le_add_left h c
lemma Isi{α}[DecidableEq α]{s₁ s₂ t₁ t₂:Finset α}(h1:s₁⊆t₁)(h2:s₂⊆t₂):s₁∩s₂⊆t₁∩t₂:=Finset.inter_subset_inter h1 h2
lemma Cbu{α β}[DecidableEq β]{s:Finset α}{t:α→Finset β}:(s.biUnion t).card<=∑x∈s,(t x).card:=Finset.card_biUnion_le
lemma Nne2{α}{s:Finset α}(h:¬s.Nonempty):s=∅:=Finset.not_nonempty_iff_eq_empty.mp h
abbrev Pi:=@pairInput
abbrev Ck:=Circuit
def QQ (w:List Bool)(g:Gate):List Bool:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
lemma Xw (C:Ck)(x:List Bool): C.wires x=C.gates.foldl QQ x:=rfl
lemma WP (gs:List Gate)(w:List Bool): (gs.foldl QQ w).length=w.length+gs.length:=by
 induction gs generalizing w with
 | nil=>simp
 | cons g gs ih=>
  rw[List.foldl_cons,ih];simp[QQ];omega
lemma ZB (gs:List Gate)(w:List Bool)(i:ℕ)(j:i < w.length): (gs.foldl QQ w).getD i false=w.getD i false:=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  simp only[List.foldl_cons];have h:i < (QQ w g).length:=by simp[QQ];omega
  rw[ih (QQ w g) h];simp[QQ,Lgd,List.getElem?_append_left j]
lemma Bg (w:List Bool)(i:ℕ)(g:w.length<=i):w.getD i false=false:=by simp[Lgd,List.getElem?_eq_none g]
lemma W6 (gs:List Gate)(w:List Bool)(j:ℕ)(t:j < gs.length): (gs.foldl QQ w).getD (w.length+j) false= (gs[j]).op.eval ((gs[j]).inputs.map fun i=>
    if i < w.length+j then (gs.foldl QQ w).getD i false else false):=by
 induction gs generalizing w j with
 | nil=>simp at t
 | cons g gs ih=>
  rw[List.foldl_cons]
  cases j with
  | zero=>
   have z:w.length < (QQ w g).length:=by simp[QQ]
   rw[Nat.add_zero,ZB gs (QQ w g) w.length z];simp only[List.getElem_cons_zero]
   have h2:(QQ w g).getD w.length false=
     g.op.eval (g.inputs.map fun i=>w.getD i false):=by
    simp[QQ,Lgd]
   rw[h2]
   congr 1
   apply List.map_congr_left
   intro i _
   by_cases q:i < w.length
   ·rw[ite_eq_left q,ZB gs (QQ w g) i (by simp[QQ];omega)]
    simp[QQ,Lgd,List.getElem?_append_left q]
   ·rw[ite_eq_right q];exact Bg w i (by omega)
  | succ j=>
   have hj':j < gs.length:=by simpa using t
   have h:=ih (QQ w g) j hj';have hl:(QQ w g).length=w.length+1:=by simp[QQ]
   rw[hl] at h;have e:w.length+(j+1)=w.length+1+j:=by omega
   simp only[List.getElem_cons_succ];rw[e];exact h
def val (C:Ck)(x:List Bool)(u:ℕ):Bool:=(C.wires x).getD u false
lemma YC {C:Ck}{j:ℕ}(g:j < C.gates.length):gateAt C j=C.gates[j]:=by simp[gateAt,Lgd,g]
lemma YH {C:Ck}{j:ℕ}(g:j < C.gates.length):gateAt C j∈C.gates:=by rw[YC g];exact List.getElem_mem g
lemma Vg {n:ℕ}{C:Ck}{x:List Bool}(hx:x.length=n){u:ℕ}(hu:u < n): val C x u=x.getD u false:=by unfold val;rw[Xw];exact ZB _ _ _ (by omega)
lemma WR {n:ℕ}{C:Ck}{x:List Bool}(hx:x.length=n){u:ℕ}(hu:n+C.gates.length<=u):val C x u=false:=by unfold val;apply Bg;rw[Xw,WP];omega
lemma XX {n:ℕ}{C:Ck}{x:List Bool}(h:x.length=n){j:ℕ}(g:j < C.gates.length): val C x (n+j)=(gateAt C j).op.eval ((gateAt C j).inputs.map fun i=>
   if i < n+j then val C x i else false):=by
 subst h;rw[YC g];exact W6 C.gates x j g
lemma BH {n:ℕ}{C:Ck}{x:List Bool}(q:x.length=n){r:ℕ}(hr:r < C.gates.length)(j:(gateAt C r).op=GateOp.or): val C x (n+r)=true↔∃i∈(gateAt C r).inputs,i < n+r/\val C x i=true:=by
 rw[XX q hr,j];simp only[GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
 constructor
 ·rintro⟨i,hi,h⟩
  by_cases g:i < n+r
  ·rw[ite_eq_left g] at h;exact⟨i,hi,g,h⟩
  ·rw[ite_eq_right g] at h;cases h
 ·rintro⟨i,hi,g,h⟩
  exact⟨i,hi,by rw[ite_eq_left g];exact h⟩
lemma Pe {n:ℕ}{C:Ck}{x:List Bool}(t:x.length=n){r:ℕ}(hr:r < C.gates.length)(q:(gateAt C r).op=GateOp.and): val C x (n+r)=true↔∀i∈(gateAt C r).inputs,i < n+r/\val C x i=true:=by
 rw[XX t hr,q];simp only[GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
 constructor
 ·intro h i j
  have h':=h i j
  by_cases g:i < n+r
  ·rw[ite_eq_left g] at h';exact⟨g,h'⟩
  ·rw[ite_eq_right g] at h';cases h'
 ·intro h i j;rw[ite_eq_left (h i j).1];exact(h i j).2
lemma VN {n:ℕ}(C:Ck)(x:Fin n->Bool)(u:Fin n): val C (List.ofFn x) u.val=x u:=by
 rw[Vg (n:=n) (by simp) u.isLt]
 simp[Lgd]
lemma Xy (n:ℕ)(C:Ck)(j:ℕ)(x:Fin n->Bool): gateVal n C j x=val C (List.ofFn x) (n+j):=rfl
def Kx (n:ℕ)(C:Ck)(w w':ℕ):Prop:=
 ∃k,k < C.gates.length/\w=n+k/\(gateAt C k).op=GateOp.or /\
  w'∈(gateAt C k).inputs/\w' < n+k
lemma Vc {n:ℕ}{C:Ck}{x:List Bool}(z:x.length=n){w t:ℕ}(h:Relation.ReflTransGen (Kx n C) w t)(hv:val C x t=true): val C x w=true:=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>exact hv
 | head hstep _ ih=>
  obtain⟨k,hk,rfl,q,g,j⟩:=hstep;exact(BH z hk q).mpr ⟨_,g,j,ih⟩
lemma WX {n:ℕ}{C:Ck}{x:List Bool}(hx:x.length=n): ∀w:ℕ,val C x w=true -> ∃g,Relation.ReflTransGen (Kx n C) w g/\val C x g=true /\ (g < n\/∃h,h < C.gates.length/\g=n+h/\(gateAt C h).op≠GateOp.or):=by
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  intro hv
  by_cases hw:w < n
  ·exact⟨w,Rr,hv,Ql hw⟩
  ·by_cases t:n+C.gates.length<=w
   ·rw[WR hx t] at hv;cases hv
   ·obtain⟨k,rfl⟩:∃k,w=n+k:=⟨w-n,by omega⟩
    have z:k < C.gates.length:=by omega
    by_cases j:(gateAt C k).op=GateOp.or
    ·obtain⟨i,a4,q,hi⟩:=(BH hx z j).mp hv
     have⟨g,hr,a5,a3⟩:=ih i q hi
     exact⟨g,Relation.ReflTransGen.head ⟨k,z,rfl,j,a4,q⟩ hr,a5,a3⟩
    ·exact⟨n+k,Rr,hv,Qr ⟨k,z,rfl,j⟩⟩
lemma Q8 {n:ℕ}(u v:Fin n):pairInput u v u=true:=by simp[pairInput]
lemma Qq {n:ℕ}(u v:Fin n):pairInput u v v=true:=by simp[pairInput]
lemma K4 {n:ℕ}(u v w:Fin n):Pi u v w=true↔w=u\/w=v:=by simp[pairInput]
lemma Qx {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj](u v:Fin n): graphFun G ∅ (Pi u v)=true↔G.Adj u v:=by
 simp only[graphFun,Finset.notMem_empty,false_and,exists_false,decide_false,
  Bool.false_or,decide_eq_true_eq,K4]
 constructor
 ·rintro⟨a,b,hab,ha,hb⟩
  rcases ha with rfl|rfl<;>rcases hb with rfl|rfl
  ·exact(G.irrefl hab).elim
  ·exact hab
  ·exact hab.symm
  ·exact(G.irrefl hab).elim
 ·intro h;exact⟨u,v,h,Ql rfl,Qr rfl⟩
lemma V2 {n:ℕ}{C:Ck}(u v:Fin n)(p:ℕ)(hv:val C (List.ofFn (Pi u v)) p=true): (∃t:Fin n,(t=u\/t=v)/\Relation.ReflTransGen (Kx n C) p t.val)\/ (∃h,h < C.gates.length/\(gateAt C h).op≠GateOp.or /\ Relation.ReflTransGen (Kx n C) p (n+h) /\ val C (List.ofFn (Pi u v)) (n+h)=true):=by
 have⟨j,hr,q,z⟩:=WX (n:=n) (C:=C) (x:=List.ofFn (Pi u v))
  (by simp) p hv
 rcases z with g|⟨h,hh,rfl,a3⟩
 ·left
  refine⟨⟨j,g⟩,?_,hr⟩
  have h1:=VN C (Pi u v) ⟨j,g⟩;rw[show (⟨j,g⟩:Fin n).val=j from rfl,q] at h1
  exact(K4 u v _).mp h1.symm
 ·right
  exact⟨h,hh,a3,hr,q⟩
lemma YR {n:ℕ}{C:Ck}(x:Fin n->Bool)(p:ℕ)(t:Fin n)(hr:Relation.ReflTransGen (Kx n C) p t.val)(ht:x t=true): val C (List.ofFn x) p=true:=
 Vc (n:=n) (by simp) hr (by rw[VN];exact ht)
lemma Bw {n:ℕ}(G:SimpleGraph (Fin n)){C:Ck}(F:(Fin n->Bool)->Bool)(z:∀u v:Fin n,F (Pi u v)=true->G.Adj u v)(g:∀x:Fin n->Bool,val C (List.ofFn x) C.output=F x)(u v:Fin n)(q:F (Pi u v)=true): ∃a,a < C.gates.length/\(gateAt C a).op≠GateOp.or /\ Relation.ReflTransGen (Kx n C) C.output (n+a) /\ val C (List.ofFn (Pi u v)) (n+a)=true:=by
 rcases V2 (C:=C) u v C.output (by rw[g];exact q) with
  ⟨t,_,hr⟩|h
 ·exfalso
  have j:=YR (Pi t t) _ t hr (Q8 t t);rw[g] at j
  exact G.irrefl (z t t j)
 ·exact h
lemma Wd {n:ℕ}{C:Ck}(F:(Fin n->Bool)->Bool)(g:∀x:Fin n->Bool,val C (List.ofFn x) C.output=F x)(a:ℕ)(hr:Relation.ReflTransGen (Kx n C) C.output (n+a))(x:Fin n->Bool)(hv:val C (List.ofFn x) (n+a)=true):F x=true:=by rw[←g];exact Vc (n:=n) (by simp) hr hv
lemma BB (n:ℕ)(gs:List Gate)(cs:List (List ℕ)): (gs.foldl (coneStep n) cs).length=cs.length+gs.length:=by
 induction gs generalizing cs with
 | nil=>simp
 | cons g gs ih=>
  rw[List.foldl_cons,ih];simp[coneStep];omega
lemma Bx (n:ℕ)(gs:List Gate): ∀i j,i∈(gs.foldl (coneStep n) []).getD j []↔ j < gs.length/\∃w∈(gs.getD j ⟨GateOp.or,[]⟩).inputs,n<=w/\w < n+j /\ (i=w-n\/i∈(gs.foldl (coneStep n) []).getD (w-n) []):=by
 induction gs using List.reverseRecOn with
 | nil=>intro i j;simp
 | append_singleton gs g ih=>
  intro i j;rw[List.foldl_append,List.foldl_cons,List.foldl_nil]
  have t:(gs.foldl (coneStep n) []).length=gs.length:=by rw[BB];simp
  have q:∀k,k < gs.length ->
    (coneStep n (gs.foldl (coneStep n) []) g).getD k []=
     (gs.foldl (coneStep n) []).getD k []:=by
   intro k hk;simp only[coneStep,Lgd];rw[List.getElem?_append_left (by omega)]
  rcases Nat.lt_trichotomy j gs.length with h|h|h
  ·have e1:(gs++[g]).getD j ⟨GateOp.or,[]⟩=gs.getD j ⟨GateOp.or,[]⟩:=by
    simp only[Lgd];rw[List.getElem?_append_left h]
   rw[q j h,ih i j,e1]
   constructor
   ·rintro⟨_,w,hw,h1,h2,h3⟩
    refine⟨by simp;omega,w,hw,h1,h2,?_⟩
    rw[q (w-n) (by omega)]
    exact h3
   ·rintro⟨_,w,hw,h1,h2,h3⟩
    refine⟨h,w,hw,h1,h2,?_⟩
    rw[q (w-n) (by omega)] at h3
    exact h3
  ·subst h
   have e1:(gs++[g]).getD gs.length ⟨GateOp.or,[]⟩=g:=by simp[Lgd]
   have z:(coneStep n (gs.foldl (coneStep n) []) g).getD gs.length []=
     (g.inputs.filter (fun w=>decide (n<=w/\w < n+gs.length))).flatMap
      (fun w=>(w-n)::(gs.foldl (coneStep n) []).getD (w-n) []):=by
    simp only[coneStep,Lgd];rw[List.getElem?_append_right (by omega)]
    simp[t]
   rw[z,e1];simp only[List.mem_flatMap,List.mem_filter,List.mem_cons,decide_eq_true_eq]
   constructor
   ·rintro⟨w,⟨hw,h1,h2⟩,h3⟩
    refine⟨by simp,w,hw,h1,h2,?_⟩
    rw[q (w-n) (by omega)]
    exact h3
   ·rintro⟨_,w,hw,h1,h2,h3⟩
    rw[q (w-n) (by omega)] at h3
    exact⟨w,⟨hw,h1,h2⟩,h3⟩
  ·have e0:(coneStep n (gs.foldl (coneStep n) []) g).getD j []=[]:=by
    simp only[coneStep,Lgd];rw[List.getElem?_eq_none (by simp;omega)]
    rfl
   rw[e0]
   constructor
   ·intro h0;simp at h0
   ·rintro⟨h0,_⟩
    simp at h0;omega
lemma KB (n:ℕ)(C:Ck)(i j:ℕ): InCone n C i j↔j < C.gates.length/\∃k,k < j/\n+k∈(gateAt C j).inputs /\ (i=k\/InCone n C i k):=by
 have h:=Bx n C.gates i j;unfold InCone cones gateAt;rw[h]
 constructor
 ·rintro⟨h0,w,hw,h1,h2,h3⟩
  refine⟨h0,w-n,by omega,?_,h3⟩
  have:n+(w-n)=w:=by omega
  rw[this];exact hw
 ·rintro⟨h0,k,hk,hw,h3⟩
  refine⟨h0,n+k,hw,by omega,by omega,?_⟩
  have:n+k-n=k:=by omega
  rw[this];exact h3
lemma Y4 {n:ℕ}{C:Ck}{i j:ℕ}(h:InCone n C i j):i < j:=by
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  obtain⟨_,k,g,_,rfl|q⟩:=(KB n C i j).mp h
  ·exact g
  ·exact(ih k g q).trans g
lemma WV {n:ℕ}{C:Ck}{i j k:ℕ}(t:InCone n C i j)(q:InCone n C j k):InCone n C i k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih=>
  obtain⟨hk,m,g,h,a4|z⟩:=(KB n C j k).mp q
  ·subst a4
   exact(KB n C i k).mpr ⟨hk,j,g,h,Qr t⟩
  ·exact(KB n C i k).mpr ⟨hk,m,g,h,Qr (ih m g z)⟩
lemma Zv {n:ℕ}{C:Ck}{w g:ℕ}(h:Relation.ReflTransGen (Kx n C) w g):g<=w:=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>exact le_rfl
 | head hstep _ ih=>
  obtain⟨k,_,rfl,_,_,j⟩:=hstep;omega
lemma B7 {n:ℕ}{C:Ck}{w z:ℕ}(h:Relation.ReflTransGen (Kx n C) w z): ∀k g,w=n+k->z=n+g->g=k\/InCone n C g k:=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>intro k g h1 t;left;omega
 | @head a c hstep hrest ih=>
  intro k g h1 t;obtain⟨k0,q,e,_,j,a6⟩:=hstep;have hk:k0=k:=by omega
  subst hk;have a7:=Zv hrest;obtain⟨k1,hk1⟩:∃k1,c=n+k1:=⟨c-n,by omega⟩;subst hk1;right;rw[KB];exact⟨q,k1,by omega,j,ih k1 g rfl t⟩
lemma WW {n:ℕ}{C:Ck}{a p h:ℕ}(ha:a < C.gates.length)(g:p∈(gateAt C a).inputs)(hp:p < n+a)(hr:Relation.ReflTransGen (Kx n C) p (n+h)):InCone n C h a:=by have j:=Zv hr;obtain⟨k1,rfl⟩:∃k1,p=n+k1:=⟨p-n,by omega⟩;rw[KB];exact⟨ha,k1,by omega,g,B7 hr k1 h rfl rfl⟩
lemma Bs (n:ℕ)(gs:List Gate)(cs:List (List ℕ)): (gs.foldl (orStep n) cs).length=cs.length+gs.length:=by
 induction gs generalizing cs with
 | nil=>simp
 | cons g gs ih=>
  rw[List.foldl_cons,ih];simp[orStep];omega
lemma B9 (n:ℕ)(gs:List Gate): ∀i j,i∈(gs.foldl (orStep n) []).getD j []↔ j < gs.length/\(i=j\/((gs.getD j ⟨GateOp.or,[]⟩).op=GateOp.or /\ ∃w∈(gs.getD j ⟨GateOp.or,[]⟩).inputs,n<=w/\w < n+j /\ i∈(gs.foldl (orStep n) []).getD (w-n) [])):=by
 induction gs using List.reverseRecOn with
 | nil=>intro i j;simp
 | append_singleton gs g ih=>
  intro i j;rw[List.foldl_append,List.foldl_cons,List.foldl_nil]
  have a5:(gs.foldl (orStep n) []).length=gs.length:=by rw[Bs];simp
  have z:∀k,k < gs.length ->
    (orStep n (gs.foldl (orStep n) []) g).getD k []=
     (gs.foldl (orStep n) []).getD k []:=by
   intro k hk;simp only[orStep,Lgd];rw[List.getElem?_append_left (by omega)]
  rcases Nat.lt_trichotomy j gs.length with h|h|h
  ·have e1:(gs++[g]).getD j ⟨GateOp.or,[]⟩=gs.getD j ⟨GateOp.or,[]⟩:=by
    simp only[Lgd];rw[List.getElem?_append_left h]
   rw[z j h,ih i j,e1]
   constructor
   ·rintro⟨_,q⟩
    refine⟨by simp;omega,?_⟩
    rcases q with q|⟨t,w,hw,h1,h2,q⟩
    ·exact Ql q
    ·refine Qr ⟨t,w,hw,h1,h2,?_⟩
     rw[z (w-n) (by omega)]
     exact q
   ·rintro⟨_,q⟩
    refine⟨h,?_⟩
    rcases q with q|⟨t,w,hw,h1,h2,q⟩
    ·exact Ql q
    ·rw[z (w-n) (by omega)] at q
     exact Qr ⟨t,w,hw,h1,h2,q⟩
  ·subst h
   have e1:(gs++[g]).getD gs.length ⟨GateOp.or,[]⟩=g:=by simp[Lgd]
   rw[e1]
   by_cases t:g.op=GateOp.or
   ·have e2:(orStep n (gs.foldl (orStep n) []) g).getD gs.length []=
      gs.length::(g.inputs.filter (fun w=>decide (n<=w/\w < n+gs.length))).flatMap
       (fun w=>(gs.foldl (orStep n) []).getD (w-n) []):=by
     simp only[orStep,Lgd];rw[List.getElem?_append_right (by omega)]
     simp[a5,t]
    rw[e2];simp only[List.mem_cons,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
    constructor
    ·rintro (q|⟨w,⟨hw,h1,h2⟩,q⟩)
     ·exact⟨by simp,Ql q⟩
     ·refine⟨by simp,Qr ⟨t,w,hw,h1,h2,?_⟩⟩
      rw[z (w-n) (by omega)]
      exact q
    ·rintro⟨_,q|⟨_,w,hw,h1,h2,q⟩⟩
     ·exact Ql q
     ·rw[z (w-n) (by omega)] at q
      exact Qr ⟨w,⟨hw,h1,h2⟩,q⟩
   ·have e2:(orStep n (gs.foldl (orStep n) []) g).getD gs.length []=[gs.length]:=by
     simp only[orStep,Lgd];rw[List.getElem?_append_right (by omega)]
     simp[a5,t]
    rw[e2];simp only[Kl]
    constructor
    ·intro q
     exact⟨by simp,Ql q⟩
    ·rintro⟨_,q|⟨hop2,_⟩⟩
     ·exact q
     ·exact(t hop2).elim
  ·have e0:(orStep n (gs.foldl (orStep n) []) g).getD j []=[]:=by
    simp only[orStep,Lgd];rw[List.getElem?_eq_none (by simp;omega)]
    rfl
   rw[e0]
   constructor
   ·intro h0;simp at h0
   ·rintro⟨h0,_⟩
    simp at h0;omega
lemma QT (n:ℕ)(C:Ck)(k g:ℕ): OrReaches n C (n+k) g↔k < C.gates.length/\(g=k\/((gateAt C k).op=GateOp.or /\ ∃i∈(gateAt C k).inputs,i < n+k/\OrReaches n C i g)):=by
 have h:=B9 n C.gates g k;unfold OrReaches orSets gateAt;have e:n+k-n=k:=by omega
 rw[e,h]
 constructor
 ·rintro⟨_,hk,j⟩
  refine⟨hk,?_⟩
  rcases j with j|⟨q,w,hw,z,t,j⟩
  ·exact Ql j
  ·exact Qr ⟨q,w,hw,t,z,j⟩
 ·rintro⟨hk,j⟩
  refine⟨by omega,hk,?_⟩
  rcases j with j|⟨q,w,hw,t,z,j⟩
  ·exact Ql j
  ·exact Qr ⟨q,w,hw,z,t,j⟩
lemma Ke {n:ℕ}{C:Ck}{w t:ℕ}(h:Relation.ReflTransGen (Kx n C) w t): ∀g,t=n+g->g < C.gates.length->OrReaches n C w g:=by
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl=>
  intro g j q;subst j
  exact(QT n C g g).mpr ⟨q,Ql rfl⟩
 | @head a c hstep hrest ih=>
  intro g j q;obtain⟨k,hk,rfl,a4,z,a3⟩:=hstep;exact(QT n C k g).mpr ⟨hk,Qr ⟨a4,c,z,a3,ih g j q⟩⟩
lemma Qz {n:ℕ}{C:Ck}(g:ℕ): ∀w,OrReaches n C w g -> Relation.ReflTransGen (Kx n C) w (n+g)/\g < C.gates.length:=by
 intro w
 induction w using Nat.strong_induction_on with
 | _ w ih=>
  intro h;have a6:n<=w:=h.1;obtain⟨k,rfl⟩:∃k,w=n+k:=⟨w-n,by omega⟩;obtain⟨z,h3⟩:=(QT n C k g).mp h
  rcases h3 with rfl|⟨t,i,hi,j,hr⟩
  ·exact⟨Rr,z⟩
  ·have⟨q,hg⟩:=ih i j hr;exact⟨Relation.ReflTransGen.head ⟨k,z,rfl,t,hi,j⟩ q,hg⟩
lemma QH {n:ℕ}{C:Ck}{w g h:ℕ}(q:OrReaches n C w g)(j:OrReaches n C (n+g) h):OrReaches n C w h:=
 Ke ((Qz g w q).1.trans (Qz h (n+g) j).1)
  h rfl (Qz h (n+g) j).2
lemma Kh {n:ℕ}{C:Ck}{p:ℕ}(u:Fin n)(q:u∈orIn n C p):Relation.ReflTransGen (Kx n C) p u.val:=by
 simp only[orIn,Finset.mem_filter,Uv,true_and] at q
 rcases q with h|⟨k,t,hr,g,j⟩
 ·rw[h]
 ·exact(Qz k p hr).1.tail ⟨k,t,rfl,g,j,by omega⟩
lemma Kb {n:ℕ}{C:Ck}{p:ℕ}(u:Fin n)(hr:Relation.ReflTransGen (Kx n C) p u.val):u∈orIn n C p:=by
 simp only[orIn,Finset.mem_filter,Uv,true_and]
 rcases Relation.ReflTransGen.cases_tail hr with h|⟨c,j,g⟩
 ·exact Ql h
 ·obtain⟨k,z,rfl,t,q,_⟩:=g;exact Qr ⟨k,z,Ke j k rfl z,t,q⟩
variable {n:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj] {C:Ck}
lemma Vr {a:ℕ}(ha:a∈tops G C): a < C.gates.length/\(gateAt C a).op=GateOp.and/\BelowF G C a:=by simpa only[tops,gatesWhere,Finset.mem_filter,Finset.mem_range] using ha
lemma Q6 {a:ℕ}(ha:a∈junk G C): a < C.gates.length/\(gateAt C a).op=GateOp.and /\ ∃x:Fin n->Bool,gateVal n C a x=true/\graphFun G ∅ x=false:=by
 rcases Fp ha with⟨_,g,h,j⟩
 exact⟨h,g,j⟩
lemma Vb (hAO:IsAO2 n C){a:ℕ}(ha:a < C.gates.length): ∃p q,(gateAt C a).inputs=[p,q]:=
 List.length_eq_two.mp (hAO.2.2 _ (YH ha))
lemma Zh (h:IsAO2 n C){a:ℕ}(ha:a < C.gates.length)(b:Fin 2): opnd C a b∈(gateAt C a).inputs:=by
 have⟨p,q,g⟩:=Vb h ha
 fin_cases b<;>simp[opnd,g]
lemma Ku (hAO:IsAO2 n C){a:ℕ}(ha:a < C.gates.length)(b:Fin 2): opnd C a b < n+a:=
 hAO.2.1 a ha _ (Zh hAO ha b)
lemma KM (h:IsAO2 n C){m z:ℕ}(hm:m < C.gates.length)(t:z∈(gateAt C m).inputs):∃b:Fin 2,z=opnd C m b:=by
 have⟨p,q,g⟩:=Vb h hm
 rcases Kp (g▸t) with rfl|j
 ·exact⟨0,by simp[opnd,g]⟩
 ·exact⟨1,by simp[opnd,g,Kl.mp j]⟩
lemma Yk (hAO:IsAO2 n C){a:ℕ}(ha:a < C.gates.length)(g:(gateAt C a).op=GateOp.and)(x:Fin n->Bool): gateVal n C a x=true↔ val C (List.ofFn x) (opnd C a 0)=true /\ val C (List.ofFn x) (opnd C a 1)=true:=by
 rw[Xy,Pe (n:=n) (by simp) ha g]
 constructor
 ·intro h
  exact⟨(h _ (Zh hAO ha 0)).2,(h _ (Zh hAO ha 1)).2⟩
 ·intro h i j
  refine⟨hAO.2.1 a ha i j,?_⟩
  obtain⟨b,rfl⟩:=KM hAO ha j
  fin_cases b
  ·exact h.1
  ·exact h.2
lemma QF (j:IsAO2 n C){a:ℕ}(ha:a < C.gates.length)(g:(gateAt C a).op=GateOp.and)(x:Fin n->Bool): gateVal n C a x=true↔∀b:Fin 2,val C (List.ofFn x) (opnd C a b)=true:=by
 rw[Yk j ha g]
 constructor
 ·intro h b;fin_cases b<;>[exact h.1;exact h.2]
 ·intro h;exact⟨h 0,h 1⟩
lemma Qn (b c:Fin 2):c=b\/c=1-b:=by
 fin_cases b<;>fin_cases c<;>decide
lemma X7 (g:IsAO2 n C){a h:ℕ}(ha:a < C.gates.length){b:Fin 2}(hr:OrReaches n C (opnd C a b) h):InCone n C h a:=
 WW ha (Zh g ha b) (Ku g ha b) (Qz h _ hr).1
lemma KK (g:IsAO2 n C){a h:ℕ}(ha:a < C.gates.length){b:Fin 2}(hr:OrReaches n C (opnd C a b) h):h < a:=by have j:=Zv (Qz h _ hr).1;have hb:=Ku g ha b;omega
lemma X1 (t:IsAO2 n C)(hT:TopForm G C){a h:ℕ}(ha:a < C.gates.length)(z:(gateAt C a).op=GateOp.and){b:Fin 2}(hr:OrReaches n C (opnd C a b) h)(hh:(gateAt C h).op=GateOp.and):h∈junk G C:=by
 have g:=(Qz h _ hr).2
 have q:¬BelowF G C h:=
  fun hb=>hT h g a ha hh hb z (X7 t ha hr)
 have j:∃x:Fin n->Bool,gateVal n C h x=true/\graphFun G ∅ x=false:=by
  by_contra Pt
  apply q
  intro x hx
  by_contra hf
  exact Pt ⟨x,hx,Bool.eq_false_iff.mpr hf⟩
 exact Fm ⟨Finset.mem_range.mpr g,hh,g,j⟩
lemma Kz {w h:ℕ}{x:Fin n->Bool}(hr:OrReaches n C w h)(g:gateVal n C h x=true):val C (List.ofFn x) w=true:=
 Vc (n:=n) (by simp) (Qz h _ hr).1 g
lemma Xh {w z:ℕ}(hr:Relation.ReflTransGen (Kx n C) w z): orIn n C z⊆orIn n C w:=
 fun x g=>Kb x (hr.trans (Kh x g))
lemma QJ {w g:ℕ}(hr:OrReaches n C w g): orIn n C (n+g)⊆orIn n C w:=
 Xh (Qz g w hr).1
lemma Be {w:ℕ}(h:w < n):orIn n C w={⟨w,h⟩}:=by
 ext x
 constructor
 ·intro g
  rcases Relation.ReflTransGen.cases_head (Kh x g) with he|⟨_,j,_⟩
  ·exact Sm (Fin.ext he.symm)
  ·obtain⟨_,_,eq,_,_,_⟩:=j;omega
 ·intro g;obtain rfl:=Sp g;exact Kb _ Rr
lemma Bc {j:ℕ}(g:(gateAt C j).op=GateOp.and):orIn n C (n+j)=∅:=by
 apply Ee.mpr
 intro x q
 rcases Relation.ReflTransGen.cases_head (Kh x q) with he|⟨_,hs,_⟩
 ·have:=x.isLt;omega
 ·obtain⟨k,_,he,h,_,_⟩:=hs
  have:k=j:=by omega
  subst k;rw[g] at h;cases h
lemma V5 (g:IsAO2 n C){m:ℕ}(j:m < C.gates.length)(a3:(gateAt C m).op=GateOp.or): orIn n C (n+m)=orIn n C (opnd C m 0)∪orIn n C (opnd C m 1):=by
 ext x
 simp only[Finset.mem_union]
 constructor
 ·intro hx
  rcases Relation.ReflTransGen.cases_head (Kh x hx) with he|⟨z,t,q⟩
  ·have:=x.isLt;omega
  ·obtain⟨k,_,eq,_,a4,_⟩:=t
   have:k=m:=by omega
   subst k;obtain⟨b,rfl⟩:=KM g j a4
   fin_cases b
   ·exact Ql (Kb x q)
   ·exact Qr (Kb x q)
 ·rintro (h|h)
  ·exact Xh (Relation.ReflTransGen.single
    ⟨m,j,rfl,a3,Zh g j 0,Ku g j 0⟩) h
  ·exact Xh (Relation.ReflTransGen.single
    ⟨m,j,rfl,a3,Zh g j 1,Ku g j 1⟩) h
lemma Yb {a:ℕ}{b:Fin 2}{x:Fin n->Bool}{t:Fin n}(ht:t∈side (n:=n) C a b)(hx:x t=true):
  val C (List.ofFn x) (opnd C a b)=true:=
 YR x _ t (Kh t ht) hx
lemma KV (h:IsAO2 n C) {a:ℕ} (ha:a < C.gates.length) (g:(gateAt C a).op=GateOp.and) {x:Fin n->Bool} {u v:Fin n} (j:u∈side (n:=n) C a 0) (hv:v∈side (n:=n) C a 1)
  (xu:x u=true) (xv:x v=true):gateVal n C a x=true:=
 (Yk h ha g x).mpr ⟨Yb j xu,Yb hv xv⟩
lemma VY (g:IsAO2 n C){a:ℕ}(ha:a∈tops G C){u v:Fin n}(h:u∈side (n:=n) C a 0)(hv:v∈side (n:=n) C a 1):
  G.Adj u v:=by
 have⟨hl,j,hb⟩:=Vr ha
 exact(Qx G u v).mp
  (hb _ (KV g hl j h hv (Q8 u v) (Qq u v)))
lemma YZ (g:IsAO2 n C){a:ℕ}(ha:a∈tops G C){d:Fin 2}{u v:Fin n}(h:u∈side (n:=n) C a d)(hv:v∈side (n:=n) C a (1-d)):
  G.Adj u v:=by
 fin_cases d
 ·exact VY g ha h hv
 ·exact(VY g ha hv h).symm
lemma W4 {a:ℕ}(ha:a∈tops G C){d:Fin 2}{u v:Fin n}(g:u∈side (n:=n) C a d)(hv:v∈side (n:=n) C a (1-d)):
  s(u,v)∈starEdges G C:=by
 unfold starEdges;refine Mbu ⟨a,ha,Mi ?_⟩
 fin_cases d
 ·exact⟨(u,v),Finset.mem_product.mpr ⟨g,hv⟩,rfl⟩
 ·exact⟨(v,u),Finset.mem_product.mpr ⟨hv,g⟩,Sw⟩
lemma QY (g:IsAO2 n C){a j:ℕ}(ha:a∈tops G C){b:Fin 2}(hr:OrReaches n C (opnd C a b) j): side (n:=n) C a (1-b)⊆wmax G C j:=by
 intro t ht;have⟨h,q,hab⟩:=Vr ha;simp only[wmax,Finset.mem_filter,Uv,true_and];intro x z hx;apply hab x;apply(QF g h q x).mpr;intro c
 rcases Qn b c with rfl|rfl
 ·exact Kz hr z
 ·exact YR x _ t (Kh t ht) hx
lemma B5 (hL:IsLeastAO G C){u v:Fin n}(j:G.Adj u v): ∃a∈tops G C,gateVal n C a (Pi u v)=true:=by
 have g (x:Fin n->Bool):val C (List.ofFn x) C.output=graphFun G ∅ x:=
  congrFun hL.2.1 x
 have⟨a,hl,q,hr,hv⟩:=Bw G (graphFun G ∅) (fun k l=>(Qx G k l).mp)
   g u v ((Qx G u v).mpr j)
 have h:=(hL.1.1 _ (YH hl)).resolve_right q
 have hb:BelowF G C a:=fun x t=>
  Wd (graphFun G ∅) g a hr x (Xy n C a x▸t)
 refine⟨a,?_,hv⟩
 simpa only[tops,gatesWhere,Finset.mem_filter,Finset.mem_range] using
  And.intro hl (And.intro h hb)
lemma Ze (hAO:IsAO2 n C)(hT:TopForm G C){a:ℕ}(ha:a < C.gates.length)(q:(gateAt C a).op=GateOp.and){b:Fin 2}{u v:Fin n}(h:val C (List.ofFn (Pi u v)) (opnd C a b)=true): (∃t∈side (n:=n) C a b,t=u\/t=v)\/
   ∃j∈junk G C,OrReaches n C (opnd C a b) j /\
    gateVal n C j (Pi u v)=true:=by
 rcases V2 (C:=C) u v _ h with⟨t,ht,hr⟩|⟨j,g,hn,hr,hv⟩
 ·exact .inl ⟨t,Kb t hr,ht⟩
 ·have hr':=Ke hr j rfl g
  exact .inr ⟨j,X1 hAO hT ha q hr'
   ((hAO.1 _ (YH g)).resolve_right hn),hr',hv⟩
lemma Yz (hAO:IsAO2 n C){w:ℕ}{x:Fin n->Bool}(hv:val C (List.ofFn x) w=true): (∃t∈orIn n C w,x t=true)\/ (∃h,h < C.gates.length/\(gateAt C h).op=GateOp.and /\ OrReaches n C w h/\gateVal n C h x=true):=by
 have⟨w',hr,j,a4⟩:=WX (n:=n) (C:=C) (x:=List.ofFn x) (by simp) w hv
 rcases a4 with g|⟨h,z,rfl,a5⟩
 ·left
  refine⟨⟨w',g⟩,Kb ⟨w',g⟩ hr,?_⟩
  have h1:=VN C x ⟨w',g⟩
  simpa only[h1] using j
 ·right
  have q:=(hAO.1 _ (YH z)).resolve_right a5;exact⟨h,z,q,Ke hr h rfl z,j⟩
lemma BV {m:ℕ}(h:m < C.gates.length)(g:(gateAt C m).op=GateOp.or)(hn:(orIn n C (n+m)).Nonempty):m∈orN G C:=by
 have⟨t,ht⟩:=hn;simp only[orN,gatesWhere,Finset.mem_filter,Finset.mem_range];refine⟨h,g,?_⟩;intro hb
 have hv:gateVal n C m (Pi t t)=true:=
  YR (Pi t t) _ t (Kh t ht) (Q8 t t)
 exact G.irrefl ((Qx G t t).mp (hb _ hv))
lemma ZW {j m:ℕ}(q:j∈junk G C)(t:m < C.gates.length)(g:(gateAt C m).op=GateOp.or)(hr:OrReaches n C (n+m) j): m∈orN G C:=by simp only[orN,gatesWhere,Finset.mem_filter,Finset.mem_range];refine⟨t,g,?_⟩;intro hb;obtain⟨_,_,x,h,hfx⟩:=Q6 q;exact Bool.false_ne_true (hfx.symm.trans (hb x (Kz hr h)))
lemma YD (j:NoFourCycle G){X:Finset (Fin n)}{a b:Fin n}(q:1 < X.card)(ha:∀x∈X,G.Adj a x)(hb:∀x∈X,G.Adj b x): a=b:=by
 by_contra ne
 have g:X⊆Finset.univ.filter (fun w=>G.Adj a w/\G.Adj b w):=by intro x h;simp[ha x h,hb x h]
 exact(Nat.not_le_of_lt q) ((Cl g).trans (j a b ne))
lemma Wf {m:ℕ}(hm:m∈lam G C)(h:∀a∈tops G C,∀x∈side (n:=n) C a 0,∀y∈side C a 1,G.Adj x y):
  ∃t:Fin n,∀x∈orIn n C (n+m),G.Adj t x/\s(t,x)∉Ustar G C:=by
 obtain⟨_,_,_,a,ha,b,z,hr⟩:=Fp hm
 have g:orIn n C (n+m)⊆side (n:=n) C a b:=
  Xh (Qz m _ hr).1
 have⟨t,ht⟩:=Finset.card_eq_one.mp z;refine⟨t,fun x q=>?_⟩;have j:t∈side (n:=n) C a (1-b):=by simp[ht]
 have hstar':s(t,x)∈starEdges G C:=by
  unfold starEdges;refine Mbu ⟨a,ha,Mi ?_⟩
  fin_cases b
  ·exact⟨(x,t),Finset.mem_product.mpr ⟨g q,j⟩,Sw⟩
  ·exact⟨(t,x),Finset.mem_product.mpr ⟨j,g q⟩,rfl⟩
 refine⟨?_,fun he=>(D2 he) hstar'⟩
 fin_cases b
 ·exact(h a ha x (g q) t j).symm
 ·exact h a ha t j x (g q)
def KD (n g w z:ℕ):ℕ:=
 if z=n+g then w else if n+g < z then z-1 else z
lemma Y8 (hL:IsLeastAO G C){g w:ℕ}(hg:g < C.gates.length)(hw:w < n+g)(aw:∀x:Fin n->Bool,gateVal n C g x=val C (List.ofFn x) w): False:=by
 let f:=KD n g w;let gs0:=C.gates.take g++C.gates.drop (g+1);let C':Ck:=⟨gs0.map (fun gt=>⟨gt.op,gt.inputs.map f⟩),f C.output⟩;have af:gs0.length=C.gates.length-1:=by simp only[gs0,List.length_append,List.length_take,List.length_drop];omega
 have ay:C'.gates.length=C.gates.length-1:=by simp only[C',List.length_map];exact af
 have a6:∀aj∈gs0,aj∈C.gates:=fun aj h=>(Kap h).elim List.mem_of_mem_take List.mem_of_mem_drop
 have q (j:ℕ) (hj:j < g) (hj0:j < gs0.length):gs0[j]=C.gates[j]:=by simp only[gs0];rw[List.getElem_append_left (by simp;omega)];simp
 have t (j:ℕ) (hj:¬j < g) (hj0:j < gs0.length):gs0[j]=C.gates[j+1]'(by omega):=by simp only[gs0];rw[List.getElem_append_right (by simp;omega)];simp only[List.length_take,List.getElem_drop];congr 1;omega
 have a4 (j:ℕ) (hj:j < C'.gates.length):gateAt C' j=⟨(gs0[j]'(by omega)).op,(gs0[j]'(by omega)).inputs.map f⟩:=by rw[YC hj];simp only[C',List.getElem_map]
 have hAO':IsAO2 n C':=⟨fun gt ac=>by obtain⟨g0,aa,rfl⟩:=List.mem_map.mp ac;exact hL.1.1 g0 (a6 g0 aa),
  fun j hj z hz=>by
   rw[a4 j hj] at hz;obtain⟨z0,a5,rfl⟩:=List.mem_map.mp hz
   by_cases al:j < g
   ·rw[q j al (by omega)] at a5;have aq:=hL.1.2.1 j (by omega) z0 (by rw[YC (by omega)];exact a5)
    simp only[f,KD];split_ifs<;>omega
   ·rw[t j al (by omega)] at a5;have aq:=hL.1.2.1 (j+1) (by omega) z0 (by rw[YC (by omega)];exact a5)
    simp only[f,KD];split_ifs<;>omega,
  fun gt ac=>by obtain⟨g0,aa,rfl⟩:=List.mem_map.mp ac;simp[hL.1.2.2 g0 (a6 g0 aa)]⟩
 have a8:∀x:Fin n->Bool,∀z:ℕ,val C' (List.ofFn x) (f z)=val C (List.ofFn x) z:=fun x z=>by
  induction z using Nat.strong_induction_on with| _ z ih=>
  by_cases ak:z < n
  ·have a9:f z=z:=by simp only[f,KD];split_ifs<;>omega
   rw[a9,Vg (n:=n) (by simp) ak,Vg (n:=n) (by simp) ak]
  by_cases ar:z=n+g
  ·subst ar;have a9:f (n+g)=w:=by simp[f,KD]
   have ax:f w=w:=by simp only[f,KD];split_ifs<;>omega
   rw[a9,←ax,ih w hw];exact(aw x).symm
  by_cases ah:n+C.gates.length<=z
  ·have ab:n+C'.gates.length<=f z:=by simp only[f,KD];split_ifs<;>omega
   rw[WR (n:=n) (by simp) ab,WR (n:=n) (by simp) ah]
  obtain⟨k,rfl⟩:∃k,z=n+k:=⟨z-n,by omega⟩;have hk:k < C.gates.length:=by omega
  have a7 (k':ℕ) (hk':k' < C'.gates.length) (hfk:f (n+k)=n+k')
    (hge:gateAt C' k'=⟨(gateAt C k).op,(gateAt C k).inputs.map f⟩)
    (hfle:∀i,i < n+k->f i < n+k'):val C' (List.ofFn x) (f (n+k))=val C (List.ofFn x) (n+k):=by
   rw[hfk,XX (n:=n) (by simp) hk',XX (n:=n) (by simp) hk,hge];simp only[List.map_map];congr 1
   apply List.map_congr_left;intro i hi;have a3:=hL.1.2.1 k hk i hi
   simp only[Function.comp_apply,ite_eq_left (hfle i a3),ite_eq_left a3];exact ih i a3
  by_cases an:k < g
  ·exact a7 k (by omega) (by simp only[f,KD];split_ifs<;>omega)
    (by rw[a4 k (by omega),q k an (by omega),YC hk]) (fun i a3=>by simp only[f,KD];split_ifs<;>omega)
  ·have am:k-1+1=k:=by omega
   exact a7 (k-1) (by omega) (by simp only[f,KD];split_ifs<;>omega)
    (by rw[a4 (k-1) (by omega),t (k-1) (by omega) (by omega),YC hk];simp only[am])
    (fun i a3=>by simp only[f,KD];split_ifs<;>omega)
 have hfun':circuitFun n C'=graphFun G ∅:=funext fun x=>(a8 x C.output).trans (congrFun hL.2.1 x);have au:=hL.2.2 C' hAO' hfun';change C.gates.length<=C'.gates.length at au;omega
def rFull (G:SimpleGraph (Fin n))[DecidableRel G.Adj](C:Ck):Finset ℕ:=
 (orN G C\lam G C).filter fun m=>
  (orIn n C (opnd C m 0)).Nonempty/\(orIn n C (opnd C m 1)).Nonempty
def rZero (G:SimpleGraph (Fin n))[DecidableRel G.Adj](C:Ck):Finset ℕ:=
 (orN G C\lam G C).filter fun m=>
  orIn n C (opnd C m 0)=∅/\orIn n C (opnd C m 1)=∅
lemma B3:mixing G C⊆orN G C\lam G C:=by intro m z;have⟨j,h⟩:=Fp z;refine Dm j (?_);intro g;obtain⟨_,h0,q,_⟩:=Fp g;have t:orIn n C (opnd C m 0)≠∅:=Nep h0;have e1:orIn n C (opnd C m 1)≠∅:=Nep q;simp[t,e1] at h
lemma Vy:Disjoint (rFull G C) (mixing G C):=by rw[Finset.disjoint_left];intro m q j;obtain⟨_,ha,hb⟩:=Fp q;obtain⟨_,g⟩:=Fp j;have h:=Nep ha;have eb:=Nep hb;simp[h,eb] at g
lemma VE:Disjoint (rFull G C) (rZero G C):=by rw[Finset.disjoint_left];intro m j h;obtain⟨_,ha,_⟩:=Fp j;obtain⟨_,g,_⟩:=Fp h;exact Nep ha g
lemma Vw:Disjoint (mixing G C) (rZero G C):=by rw[Finset.disjoint_left];intro m q j;obtain⟨_,g⟩:=Fp q;obtain⟨_,h,eb⟩:=Fp j;simp[h,eb] at g
lemma VM: (rFull G C).card+(mixing G C).card+(rZero G C).card= (orN G C\lam G C).card:=by
 have g:rFull G C∪mixing G C∪rZero G C=orN G C\lam G C:=by
  ext m
  simp only[Finset.mem_union,rFull,rZero,mixing,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  ·rintro ((⟨hm,_⟩|⟨hmN,hxor⟩)|⟨hm,_⟩)
   ·exact hm
   ·exact Dp (B3 (Fk hmN hxor))
   ·exact hm
  ·intro hm
   by_cases h0:orIn n C (opnd C m 0)=∅<;>by_cases h:orIn n C (opnd C m 1)=∅
   ·exact Qr ⟨hm,h0,h⟩
   ·exact Ql (Qr ⟨hm.1,by simp[h0,h]⟩)
   ·exact Ql (Qr ⟨hm.1,by simp[h0,h]⟩)
   ·exact Ql (Ql ⟨hm,Nem h0,
     Nem h⟩)
 rw[←g,Cud,Cud Vy];exact Finset.disjoint_union_left.mpr ⟨VE,Vw⟩
lemma KY (ag:IsAO2 n C){w j:ℕ}(hj:j∈junk G C)(hr:OrReaches n C w j)(Pt:(orIn n C w).Nonempty): ∃m∈mixing G C,OrReaches n C w m/\OrReaches n C (n+m) j:=by
 have⟨aa,_⟩:=Qz j w hr
 induction aa using Relation.ReflTransGen.head_induction_on with
 | refl=>
  rw[Bc (Q6 hj).2.1] at Pt
  exact(Nne Pt).elim
 | @head u z hstep hrest ih=>
  obtain⟨m,hm,rfl,q,a6,af⟩:=hstep
  have a4:OrReaches n C (n+m) j:=
   Ke (Relation.ReflTransGen.head ⟨m,hm,rfl,q,a6,af⟩ hrest)
    j rfl (Q6 hj).1
  by_cases ah:(orIn n C z).Nonempty
  ·have⟨m',ak,ae,aj⟩:=ih (Ke hrest j rfl (Q6 hj).1) ah
   exact⟨m',ak,
    Ke (Relation.ReflTransGen.head ⟨m,hm,rfl,q,a6,af⟩
     (Qz m' z ae).1) m' rfl (Qz m' z ae).2,
    aj⟩
  ·have t:orIn n C z=∅:=Nne2 ah
   obtain⟨b,rfl⟩:=KM ag hm a6
   have al:(orIn n C (opnd C m (1-b))).Nonempty:=by
    rw[V5 ag hm q] at Pt;have⟨x,hx⟩:=Pt
    match b with
    | ⟨0,_⟩=>
     have h:orIn n C (opnd C m 0)=∅:=t
     rcases Up hx with h0|h1
     ·rw[h] at h0;exact(N0 h0).elim
     ·exact⟨x,h1⟩
    | ⟨1,_⟩=>
     have g:orIn n C (opnd C m 1)=∅:=t
     rcases Up hx with h0|h1
     ·exact⟨x,h0⟩
     ·rw[g] at h1;exact(N0 h1).elim
   have a9:m∈mixing G C:=by
    refine Fk (ZW hj hm q a4) (?_)
    have a5:orIn n C (opnd C m (1-b))≠∅:=Nep al
    match b with
    | ⟨0,_⟩=>
     have h:orIn n C (opnd C m 0)=∅:=t;have a7:orIn n C (opnd C m 1)≠∅:=a5
     simp[h,a7]
    | ⟨1,_⟩=>
     have g:orIn n C (opnd C m 1)=∅:=t;have ad:orIn n C (opnd C m 0)≠∅:=a5;simp[g,ad]
   exact⟨m,a9,(QT n C m m).mpr ⟨hm,Ql rfl⟩,a4⟩
lemma Xf (z:IsAO2 n C){w a b:ℕ}(ha:a∈junk G C)(a7:b∈junk G C)(Pt:a≠b)(j:orIn n C w=∅)(hra:OrReaches n C w a)(hrb:OrReaches n C w b): ∃q∈rZero G C,OrReaches n C w q:=by
 have a8:n<=w:=hra.1;obtain⟨m,rfl⟩:∃m,w=n+m:=⟨w-n,by omega⟩;obtain⟨t,a3⟩:=(QT n C m a).mp hra;obtain⟨_,a4⟩:=(QT n C m b).mp hrb
 have g:(gateAt C m).op=GateOp.or:=by
  rcases a3 with rfl|⟨g,_⟩
  ·rcases a4 with hba|⟨g,_⟩
   ·exact(Pt hba.symm).elim
   ·exact g
  ·exact g
 have hsub:=V5 z t g;rw[j] at hsub
 have e0:orIn n C (opnd C m 0)=∅:=by have:=Finset.union_eq_empty.mp hsub.symm;exact this.1
 have e1:orIn n C (opnd C m 1)=∅:=by have:=Finset.union_eq_empty.mp hsub.symm;exact this.2
 have a5:m∈orN G C:=ZW ha t g hra
 have h:m∉lam G C:=by intro hl;obtain⟨_,h0,_,_⟩:=Fp hl;rw[e0] at h0;exact Nne h0
 exact⟨m,Fm ⟨Dm a5 h,e0,e1⟩,
  (QT n C m m).mpr ⟨t,Ql rfl⟩⟩
lemma KZ (h:IsAO2 n C){m:ℕ}(t:m∈mixing G C): (orIn n C (n+m)).Nonempty:=by
 have⟨j,g⟩:=Fp t
 have hm':m < C.gates.length/\(gateAt C m).op=GateOp.or/\¬BelowF G C m:=by simpa only[orN,gatesWhere,Finset.mem_filter,Finset.mem_range] using j
 rw[V5 h hm'.1 hm'.2.1]
 by_cases h0:orIn n C (opnd C m 0)=∅
 ·have q:orIn n C (opnd C m 1)≠∅:=by intro e;simp[h0,e] at g
  exact(Nem q).mono Sur
 ·exact(Nem h0).mono Sul
lemma Yp (a3:IsAO2 n C) (h4:NoFourCycle G) {m:ℕ} (hm:m∈mixing G C) {c w1 q:Fin n} {t1 t2:ℕ} {d1 d2:Fin 2} (a8:t1∈tops G C) (ad:t2∈tops G C) (hr1:OrReaches n C (opnd C t1 d1) m) (aa:OrReaches n C (opnd C t2 d2) m) (a6:w1∈side (n:=n) C t1 (1-d1)) (hw2:q∈side (n:=n) C t2 (1-d2))
  (he1:s(c,w1)∈Ustar G C) (he2:s(c,q)∈Ustar G C):w1=q:=by
 by_contra Pt
 have⟨u,hu⟩:=KZ a3 hm;have a7:u∈side (n:=n) C t1 d1:=QJ hr1 hu;have ab:u∈side (n:=n) C t2 d2:=QJ aa hu;have h:G.Adj u w1:=YZ a3 a8 a7 a6;have j:G.Adj u q:=YZ a3 ad ab hw2;have g:G.Adj c w1:=Eg (D1 he1);have t:G.Adj c q:=Eg (D1 he2)
 have ac:u=c:=YD h4 (X:={w1,q}) (by rw[Cp Pt];omega)
  (fun x hx=>by rcases Nsp hx with rfl|z
                ·exact h
                ·rw[Sp z];exact j)
  (fun x hx=>by rcases Nsp hx with rfl|z
                ·exact g
                ·rw[Sp z];exact t)
 subst ac;exact(D2 he1) (W4 a8 a7 a6)
def WH (n:ℕ)(C:Ck)(X:Finset (Fin n))(p q:ℕ):Prop:=
 Kx n C p q/\1 < (orIn n C p∩X).card/\(orIn n C q∩X).Nonempty
def Yr (n:ℕ)(C:Ck)(X:Finset (Fin n)):=
 Relation.ReflTransGen (WH n C X)
lemma YP {X:Finset (Fin n)}{w z:ℕ}(h:Yr n C X w z):Relation.ReflTransGen (Kx n C) w z:=by
 induction h with
 | refl=>exact Rr
 | tail _ step ih=>exact ih.tail step.1
noncomputable def X3 (n:ℕ)(C:Ck)(X:Finset (Fin n))(w:ℕ):Finset ℕ:=by
 classical
 exact(Finset.range (w+1)).filter fun z=>
  Yr n C X w z/\(orIn n C z∩X).Nonempty
lemma Zp {X:Finset (Fin n)}{w z:ℕ}: z∈X3 n C X w↔Yr n C X w z/\(orIn n C z∩X).Nonempty:=by
 classical
 simp only[X3,Finset.mem_filter,Finset.mem_range];exact⟨And.right,fun h=>⟨Nat.lt_succ_of_le (Zv (YP h.1)),h⟩⟩
lemma VG {X:Finset (Fin n)}{w:ℕ}{x:Fin n}(q:x∈X)(path:Relation.ReflTransGen (Kx n C) w x.val): ∃z,Yr n C X w z/\(orIn n C z∩X).card<=1/\x∈orIn n C z:=by
 induction path using Relation.ReflTransGen.head_induction_on with
 | refl=>
  refine⟨x.val,Rr,?_,Kb x Rr⟩
  rw[Be x.isLt]
  exact(Cl Il).trans_eq (Cs _)
 | @head a b step path ih=>
  by_cases g:1 < (orIn n C a∩X).card
  ·have⟨z,hz,h,mem⟩:=ih
   have j:x∈orIn n C b:=Kb x path
   exact⟨z,hz.head ⟨step,g,⟨x,Im j q⟩⟩,h,mem⟩
  ·exact⟨a,Rr,by omega,Kb x (path.head step)⟩
lemma Yv (hAO:IsAO2 n C)(h4:NoFourCycle G){c:Fin n}{X:Finset (Fin n)}{W:Finset ℕ}(hW:∀w∈W,w < n+C.gates.length)(hX:X⊆W.biUnion (orIn n C))(be:∀x∈X,G.Adj c x)(af:Fin n)(aa:∀x∈X,x≠af->s(c,x)∈Ustar G C): ∃P⊆rFull G C,X.card<=P.card+W.card /\ ∀p∈P,(∃w∈W,OrReaches n C w p)/\1 < (orIn n C (n+p)∩X).card:=by
 classical
 let R0:=W.filter fun w=>(orIn n C w∩X).Nonempty;let cone:=R0.biUnion (X3 n C X);let ay (z:ℕ):=1 < (orIn n C z∩X).card;let internal:=cone.filter ay;let frontier:=cone\internal;let split:=internal.filter fun z=>(orIn n C (opnd C (z-n) 0)∩X).Nonempty/\(orIn n C (opnd C (z-n) 1)∩X).Nonempty;let pass:=internal\split;have ag:R0⊆cone:=fun w hw=>Mbu ⟨w,hw,Zp.mpr ⟨.refl,(Fp hw).2⟩⟩;have bj:R0.card<=W.card:=Cl (Fs _ _)
 have q (z:ℕ) (hz:z∈cone):∃w∈R0,Yr n C X w z/\(orIn n C z∩X).Nonempty:=by have⟨w,hw,bp⟩:=Bup hz;exact⟨w,hw,Zp.mp bp⟩
 have a8 (z:ℕ) (hz:z∈internal):n<=z:=by
  by_contra! a7;have h:1 < (orIn n C z∩X).card:=(Fp hz).2
  rw[Be a7] at h;have:=(Cl (Il:({⟨z,a7⟩}:Finset (Fin n))∩X⊆{⟨z,a7⟩})).trans_eq (Cs _);omega
 have a5 (z:ℕ) (hz:z∈cone):z < n+C.gates.length:=by obtain⟨w,hw,hr,_⟩:=q z hz;have:=Zv (YP hr);have:=hW w (Fp hw).1;omega
 let g (z:ℕ):Finset ℕ:=({opnd C (z-n) 0,opnd C (z-n) 1}:Finset ℕ).filter fun y=>(orIn n C y∩X).Nonempty
 have a9:cone\R0⊆internal.biUnion g:=fun y hy=>by
  have⟨cy,aq⟩:=Dp hy;have⟨w,hw,hr,bk⟩:=q y cy
  rcases Relation.ReflTransGen.cases_tail hr with rfl|⟨z,al,⟨i,hi,eq,_,au,_⟩,b4,_⟩
  ·exact(aq hw).elim
  ·have bf:z∈internal:=Fk (Mbu ⟨w,hw,Zp.mpr ⟨al,Finset.card_pos.mp (by omega)⟩⟩) b4
   have⟨b,hb⟩:=KM hAO hi au;refine Mbu ⟨z,bf,Fk (?_) bk⟩;rw[show z-n=i by omega,hb];fin_cases b<;>simp
 have ab:∀z∈pass,(g z).card<=1:=fun z hz=>by
  have⟨j,ar⟩:=Dp hz;have b9:¬((orIn n C (opnd C (z-n) 0)∩X).Nonempty/\(orIn n C (opnd C (z-n) 1)∩X).Nonempty):=fun h=>ar (Fk j h)
  by_cases h0:(orIn n C (opnd C (z-n) 0)∩X).Nonempty
  ·exact(Cl (show g z⊆{opnd C (z-n) 0} from fun y hy=>by
    have⟨hm,Pt⟩:=Fp hy;rcases Nsp hm with rfl|ak;exact Ss _;rw[Sp ak] at Pt;exact(b9 ⟨h0,Pt⟩).elim)).trans_eq (Cs _)
  ·exact(Cl (show g z⊆{opnd C (z-n) 1} from fun y hy=>by
    have⟨hm,Pt⟩:=Fp hy;rcases Nsp hm with rfl|ak;exact(h0 Pt).elim;exact ak)).trans_eq (Cs _)
 have ah:(internal.biUnion g).card<=pass.card+2*split.card:=by
  have a6:∀z∈split,(g z).card<=2:=fun z _=>(Finset.card_filter_le _ _).trans ((Cil _ _).trans_eq (by simp))
  have bm:split⊆internal:=Fs _ _;have bq:pass∪split=internal:=Finset.sdiff_union_of_subset bm
  have h1:(internal.biUnion g).card<=∑z∈pass,(g z).card+∑z∈split,(g z).card:=by
   calc (internal.biUnion g).card<=∑z∈internal,(g z).card:=Cbu
    _=∑z∈pass,(g z).card+∑z∈split,(g z).card:=by rw[←bq,Finset.sum_union Finset.sdiff_disjoint]
  have h2:=Nat.add_le_add (Sls ab) (Sls a6);simp only[Finset.sum_const,smul_eq_mul,mul_one] at h2;omega
 have aj:frontier.card<=split.card+W.card:=by have h0:=(Cl a9).trans ah;have h1:=Csd ag;have h2:=Csd (Fs ay cone);have h3:=Csd (Fs _ internal:split⊆internal);change (cone\R0).card+R0.card=cone.card at h1;change frontier.card+internal.card=cone.card at h2;change pass.card+split.card=internal.card at h3;omega
 let P:=split.image (fun z=>z-n)
 have bl:P.card=split.card:=Finset.card_image_of_injOn fun x hx y hy e=>by have:=a8 x (Fp hx).1;have:=a8 y (Fp hy).1;change x-n=y-n at e;omega
 have aw:P⊆rFull G C:=fun k hk=>by
  obtain⟨z,hz,rfl⟩:=Mip hk;have⟨j,h0X,h1X⟩:=Fp hz;have nz:=a8 z j;have eq:n+(z-n)=z:=by omega
  have ae:z-n < C.gates.length:=by have:=a5 z (Fp j).1;omega
  have ad:1 < (orIn n C (n+(z-n))∩X).card:=by rw[eq];exact(Fp j).2
  have bg:(gateAt C (z-n)).op=GateOp.or:=(hAO.1 _ (YH ae)).resolve_left fun bd=>by rw[Bc bd,Finset.empty_inter,Finset.card_empty] at ad;omega
  have⟨x1,ap,x2,az,b8⟩:=Finset.one_lt_card.mp ad
  refine Fm ⟨Dm (BV ae bg ⟨x1,(I1 ap)⟩) (fun b7=>by
   have⟨t,ht⟩:=Wf b7 (fun a ha u hu v hv=>VY hAO ha hu hv);obtain rfl:t=c:=YD h4 ad (fun y hy=>(ht y (I1 hy)).1) (fun y hy=>be y (I2 hy))
   by_cases h1g:x1=af
   ·exact(ht x2 (I1 az)).2 (aa x2 (I2 az) (fun e=>b8 (h1g.trans e.symm)))
   ·exact(ht x1 (I1 ap)).2 (aa x1 (I2 ap) h1g)),h0X.mono Il,h1X.mono Il⟩
 refine⟨P,aw,?_,fun p hp=>by
  obtain⟨z,hz,rfl⟩:=Mip hp;have j:=(Fp hz).1;have nz:=a8 z j;have eq:n+(z-n)=z:=by omega
  have ae:z-n < C.gates.length:=by have:=a5 z (Fp j).1;omega
  obtain⟨w,b6,hr,_⟩:=q z (Fp j).1
  exact⟨⟨w,(Fp b6).1,Ke (YP hr) (z-n) eq.symm ae⟩,eq.symm▸(Fp j).2⟩⟩
 let am (z:ℕ):=orIn n C z∩X
 have bb:X⊆frontier.biUnion am:=fun x hx=>by
  have⟨w,hw,ax⟩:=Bup (hX hx);have⟨z,al,an,b3⟩:=VG hx (Kh x ax)
  exact Mbu ⟨z,Dm (Mbu ⟨w,Fk hw ⟨x,Im ax hx⟩,
   Zp.mpr ⟨al,⟨x,Im b3 hx⟩⟩⟩) (fun bh=>(Nat.not_le_of_lt (Fp bh).2) an),Im b3 hx⟩
 have h1:=(Cl bb).trans (Cbu.trans (Sls (s:=frontier) fun z hz=>
  Nat.le_of_not_gt fun h=>(D2 hz) (Fk (D1 hz) h)))
 simp only[Finset.sum_const,smul_eq_mul,mul_one] at h1;omega
lemma Ky (j:IsAO2 n C)(t:NoFourCycle G){c:Fin n}{X:Finset (Fin n)}{W:Finset ℕ}(hW:∀w∈W,w < n+C.gates.length)(q:X⊆W.biUnion (orIn n C))(g:∀x∈X,s(c,x)∈Ustar G C): ∃P⊆rFull G C,X.card<=P.card+W.card /\ ∀p∈P,(∃w∈W,OrReaches n C w p)/\1 < (orIn n C (n+p)∩X).card:=
 Yv j t hW q
  (fun x h=>Eg (Dp (g x h)).1) c (fun x h _=>g x h)
lemma XV (q:IsAO2 n C)(h4:NoFourCycle G){c:Fin n}{X:Finset (Fin n)}{w:ℕ}(hw:w < n+C.gates.length)(hX:X⊆orIn n C w)(h:∀x∈X,s(c,x)∈Ustar G C): ∃P⊆rFull G C,X.card<=P.card+1 /\ ∀p∈P,OrReaches n C w p/\1 < (orIn n C (n+p)∩X).card:=by
 have⟨P,t,g,j⟩:=Ky q h4 (W:={w})
  (fun z hz=>by rw[Sp hz];exact hw)
  (by simpa using hX) h
 refine⟨P,t,by simpa using g,fun p hp=>?_⟩
 obtain⟨⟨w',hw',hr⟩,hbig⟩:=j p hp;rw[Sp hw'] at hr;exact⟨hr,hbig⟩
lemma KE {P1 P2:Finset ℕ}{W1 W2:Finset ℕ}{L1 L2:Finset (Fin n)}(h1:∀p∈P1,(∃w∈W1,OrReaches n C w p)/\1 < (orIn n C (n+p)∩L1).card)(h2:∀p∈P2,(∃w∈W2,OrReaches n C w p)/\1 < (orIn n C (n+p)∩L2).card)(j:(W1.biUnion (orIn n C)∩L2).card<=1\/(W2.biUnion (orIn n C)∩L1).card<=1): Disjoint P1 P2:=by
 rw[Finset.disjoint_left];intro p z a3;obtain⟨⟨w1,hw1,hr1⟩,hbig1⟩:=h1 p z;obtain⟨⟨w2,hw2,hr2⟩,hbig2⟩:=h2 p a3
 rcases j with hs|hs
 ·have g:orIn n C (n+p)∩L2⊆W1.biUnion (orIn n C)∩L2:=by
   intro x t;have⟨h,q⟩:=Ip t;exact Im (Mbu ⟨w1,hw1,QJ hr1 h⟩) q
  exact Nat.not_le_of_lt hbig2 ((Cl g).trans hs)
 ·have g:orIn n C (n+p)∩L1⊆W2.biUnion (orIn n C)∩L1:=by
   intro x t;have⟨h,q⟩:=Ip t;exact Im (Mbu ⟨w2,hw2,QJ hr2 h⟩) q
  exact Nat.not_le_of_lt hbig1 ((Cl g).trans hs)
lemma Kw (h4:NoFourCycle G){P1 P2:Finset ℕ}{W1 W2:Finset ℕ}{L1 L2:Finset (Fin n)}{c1 c2:Fin n}(Pt:c1≠c2)(z:∀p∈P1,(∃w∈W1,OrReaches n C w p)/\1 < (orIn n C (n+p)∩L1).card)(t:∀p∈P2,(∃w∈W2,OrReaches n C w p)/\1 < (orIn n C (n+p)∩L2).card)(h:∀w∈W1,∀x∈orIn n C w,G.Adj c1 x)(g:∀y∈L2,G.Adj c2 y):Disjoint P1 P2:=by
 refine KE z t (Ql ?_)
 have j:W1.biUnion (orIn n C)∩L2⊆Finset.univ.filter (fun x=>G.Adj c1 x/\G.Adj c2 x):=by intro x hx;have⟨hW,hL⟩:=Ip hx;have⟨w,hw,q⟩:=Bup hW;exact Fm ⟨Uv _,h w hw x q,g x hL⟩
 exact(Cl j).trans (h4 c1 c2 Pt)
lemma Xg (hT:TopForm G C){h g:ℕ}(t:h < C.gates.length)(j:(gateAt C h).op=GateOp.and)(hg:g < C.gates.length)(z:(gateAt C g).op=GateOp.and)(hc:InCone n C h g):h∈junk G C:=by
 have a3:¬BelowF G C h:=fun hb=>hT h t g hg j hb z hc
 have q:∃x:Fin n->Bool,gateVal n C h x=true/\graphFun G ∅ x=false:=by
  by_contra Pt
  apply a3
  intro x hx
  by_contra hf
  exact Pt ⟨x,hx,Bool.eq_false_iff.mpr hf⟩
 exact Fm ⟨Finset.mem_range.mpr t,j,t,q⟩
lemma Kk {a b j:ℕ}(hs:junk G C={a,b})(g:j∈junk G C): j=a\/j=b:=by simpa only[hs,Finset.mem_insert,Finset.mem_singleton] using g
lemma Wh (hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b){h:ℕ}(hh:h < C.gates.length)(g:(gateAt C h).op=GateOp.and)(q:InCone n C h a):False:=by
 have ha:a∈junk G C:=by simp[hs]
 have z:=Xg hT hh g (Q6 ha).1 (Q6 ha).2.1 q;have t:=Y4 q;have j:=Y4 hab
 rcases Kk hs z with rfl|rfl<;>omega
lemma ZQ (j:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b)(d:Fin 2)(x:Fin n->Bool): val C (List.ofFn x) (opnd C a d)=true↔∃u∈side (n:=n) C a d,x u=true:=by
 have ha:a∈junk G C:=by simp[hs]
 constructor
 ·intro hv
  rcases Yz j hv with⟨u,t,g⟩|⟨h,z,q,hr,_⟩
  ·exact⟨u,t,g⟩
  ·exact(Wh hT hs hab z q (X7 j (Q6 ha).1 hr)).elim
 ·rintro⟨u,t,g⟩
  exact Yb t g
lemma Qv (g:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b)(x:Fin n->Bool): gateVal n C a x=true↔ (∃u∈side (n:=n) C a 0,x u=true)/\(∃v∈side (n:=n) C a 1,x v=true):=by
 have ha:a∈junk G C:=by simp[hs]
 rw[Yk g (Q6 ha).1 (Q6 ha).2.1,
  ZQ g hT hs hab 0,ZQ g hT hs hab 1]
lemma Yj (hL:IsLeastAO G C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b): ¬(side (n:=n) C a 0⊆side (n:=n) C a 1) /\
  ¬(side (n:=n) C a 1⊆side (n:=n) C a 0):=by
 have ha:a∈junk G C:=by simp[hs]
 constructor
 ·intro g
  apply Y8 hL (Q6 ha).1 (Ku hL.1 (Q6 ha).1 0)
  intro x;apply Bool.eq_iff_iff.mpr;rw[Qv hL.1 hT hs hab,ZQ hL.1 hT hs hab 0]
  exact⟨And.left,fun ⟨u,hu,hxu⟩=>⟨⟨u,hu,hxu⟩,⟨u,g hu,hxu⟩⟩⟩
 ·intro g
  apply Y8 hL (Q6 ha).1 (Ku hL.1 (Q6 ha).1 1)
  intro x;apply Bool.eq_iff_iff.mpr;rw[Qv hL.1 hT hs hab,ZQ hL.1 hT hs hab 1];exact⟨And.right,fun ⟨u,hu,hxu⟩=>⟨⟨u,g hu,hxu⟩,⟨u,hu,hxu⟩⟩⟩
lemma XN (hAO:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b): ∀k,k < b->(a=k\/InCone n C a k)->InCone n C k b->OrReaches n C (n+k) a:=by
 have hb:b∈junk G C:=by simp[hs]
 have ha:a∈junk G C:=by simp[hs]
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih=>
  intro t a5 h
  rcases a5 with rfl|q
  ·exact(QT n C a a).mpr ⟨(Q6 ha).1,Ql rfl⟩
  ·have g:k < C.gates.length:=lt_trans t (Q6 hb).1
   have a3:(gateAt C k).op=GateOp.or:=by
    rcases hAO.1 _ (YH g) with a4|a7
    ·have aa:=Xg hT g a4 (Q6 hb).1 (Q6 hb).2.1 h
     rcases Kk hs aa with rfl|rfl
     ·exact(Nat.lt_irrefl _ (Y4 q)).elim
     ·omega
    ·exact a7
   obtain⟨_,m,j,z,a9⟩:=(KB n C a k).mp q
   have a8:InCone n C m b:=
    WV ((KB n C m k).mpr ⟨g,m,j,z,Ql rfl⟩) h
   have a6:OrReaches n C (n+m) a:=ih m j (lt_trans j t) a9 a8;exact(QT n C k a).mpr ⟨g,Qr ⟨a3,n+m,z,by omega,a6⟩⟩
lemma B8 (g:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hab:InCone n C a b): ∃d:Fin 2,OrReaches n C (opnd C b d) a:=by
 have hb:b∈junk G C:=by simp[hs]
 obtain⟨q,k,j,h,z⟩:=(KB n C a b).mp hab;have⟨d,hd⟩:=KM g q h;have t:InCone n C k b:=(KB n C k b).mpr ⟨q,k,j,h,Ql rfl⟩;refine⟨d,?_⟩;rw[←hd];exact XN g hT hs hab k j z t
lemma ZG (g:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b}){d:Fin 2}{h:ℕ}(j:(gateAt C h).op=GateOp.and)(hr:OrReaches n C (opnd C b d) h):h=a:=by
 have hb:b∈junk G C:=by simp[hs]
 have q:=X1 g hT (Q6 hb).1 (Q6 hb).2.1 hr j;have t:=KK g (Q6 hb).1 hr
 rcases Kk hs q with rfl|rfl
 ·rfl
 ·omega
lemma KQ (q:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b}){d:Fin 2}(a3:¬OrReaches n C (opnd C b d) a)(x:Fin n->Bool): val C (List.ofFn x) (opnd C b d)=true↔∃u∈side (n:=n) C b d,x u=true:=by
 constructor
 ·intro hv
  rcases Yz q hv with⟨u,z,g⟩|⟨h,_,t,hr,_⟩
  ·exact⟨u,z,g⟩
  ·have j:=ZG q hT hs t hr
   subst j
   exact(a3 hr).elim
 ·rintro⟨u,z,g⟩
  exact Yb z g
lemma QD (q:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b}){d:Fin 2}(z:OrReaches n C (opnd C b d) a)(x:Fin n->Bool): val C (List.ofFn x) (opnd C b d)=true↔ gateVal n C a x=true\/∃u∈side (n:=n) C b d,x u=true:=by
 constructor
 ·intro hv
  rcases Yz q hv with⟨u,hu,g⟩|⟨h,_,t,hr,a4⟩
  ·exact Qr ⟨u,hu,g⟩
  ·have j:=ZG q hT hs t hr
   subst j
   exact Ql a4
 ·rintro (ha|⟨u,hu,g⟩)
  ·exact Kz z ha
  ·exact Yb hu g
lemma ZA (hL:IsLeastAO G C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b})(hr0:OrReaches n C (opnd C b 0) a)(hr1:OrReaches n C (opnd C b 1) a): ¬(side (n:=n) C b 0⊆side (n:=n) C b 1) /\
  ¬(side (n:=n) C b 1⊆side (n:=n) C b 0):=by
 have hb:b∈junk G C:=by simp[hs]
 constructor
 ·intro g
  apply Y8 hL (Q6 hb).1 (Ku hL.1 (Q6 hb).1 0)
  intro x;apply Bool.eq_iff_iff.mpr
  rw[Yk hL.1 (Q6 hb).1 (Q6 hb).2.1,
   QD hL.1 hT hs hr0,QD hL.1 hT hs hr1]
  constructor
  ·exact And.left
  ·intro h0
   refine⟨h0,?_⟩
   rcases h0 with ha|⟨u,j,h⟩
   ·exact Ql ha
   ·exact Qr ⟨u,g j,h⟩
 ·intro g
  apply Y8 hL (Q6 hb).1 (Ku hL.1 (Q6 hb).1 1)
  intro x;apply Bool.eq_iff_iff.mpr
  rw[Yk hL.1 (Q6 hb).1 (Q6 hb).2.1,
   QD hL.1 hT hs hr0,QD hL.1 hT hs hr1]
  constructor
  ·exact And.right
  ·intro q
   refine⟨?_,q⟩
   rcases q with ha|⟨u,j,h⟩
   ·exact Ql ha
   ·exact Qr ⟨u,g j,h⟩
def Joint (G:SimpleGraph (Fin n))[DecidableRel G.Adj](C:Ck)(j k:ℕ):Prop:=
 ∀x:Fin n->Bool,gateVal n C j x=true->gateVal n C k x=true ->
  graphFun G ∅ x=true
lemma Bn {j k:ℕ}(h:Joint G C j k):Joint G C k j:=fun x q g=>h x g q
lemma Zu (j:IsAO2 n C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b}){db:Fin 2}(hrb:OrReaches n C (opnd C b db) a)(z:Joint G C a b): ¬OrReaches n C (opnd C b (1-db)) a /\ (side (n:=n) C b db).Nonempty /\
  side (n:=n) C b (1-db)⊆wmax G C a:=by
 have ha:a∈junk G C:=by simp[hs]
 have hb:b∈junk G C:=by simp[hs]
 have a4:¬OrReaches n C (opnd C b (1-db)) a:=by
  intro a3;obtain⟨_,_,x,g,hfx⟩:=Q6 ha
  have h:gateVal n C b x=true:=(QF j (Q6 hb).1 (Q6 hb).2.1 x).mpr
   fun i=>by
    rcases Qn db i with rfl|rfl
    ·exact Kz hrb g
    ·exact Kz a3 g
  exact Bool.false_ne_true (hfx.symm.trans (z x g h))
 have Pt:(side (n:=n) C b db).Nonempty:=by
  by_contra q
  have he:side (n:=n) C b db=∅:=Nne2 q;obtain⟨_,_,x,h,hfx⟩:=Q6 hb;have hv:=(QF j (Q6 hb).1 (Q6 hb).2.1 x).mp h db
  rcases(QD j hT hs hrb x).mp hv with g|⟨u,hu,_⟩
  ·exact Bool.false_ne_true (hfx.symm.trans (z x g h))
  ·rw[he] at hu;exact N0 hu
 have t:side (n:=n) C b (1-db)⊆wmax G C a:=by
  intro w hw;refine Fk (Uv _) (fun x g a5=>?_)
  have h:gateVal n C b x=true:=(QF j (Q6 hb).1 (Q6 hb).2.1 x).mpr
   fun i=>by
    rcases Qn db i with rfl|rfl
    ·exact Kz hrb g
    ·exact Yb hw a5
  exact z x g h
 exact⟨a4,Pt,t⟩
lemma ZD (hL:IsLeastAO G C)(hT:TopForm G C){a b:ℕ}(hs:junk G C={a,b}){u v:Fin n}(he:s(u,v)∈Ustar G C): ∃t∈tops G C,∃d:Fin 2,∃j∈junk G C, gateVal n C t (Pi u v)=true /\ OrReaches n C (opnd C t d) j /\ gateVal n C j (Pi u v)=true /\ ((∃w∈side (n:=n) C t (1-d),w=u\/w=v)\/
       (Joint G C a b/\gateVal n C a (Pi u v)=true /\
        gateVal n C b (Pi u v)=true /\
        ∃k∈junk G C,k≠j/\OrReaches n C (opnd C t (1-d)) k)):=by
  have af:G.Adj u v:=Eg (D1 he);have⟨t,ht,a4⟩:=B5 hL af;have⟨q,h,aj⟩:=Vr ht;have a7:=(QF hL.1 q h (Pi u v)).mp a4
  rcases Ze hL.1 hT q h (b:=0) (a7 0) with⟨x,hx,ab⟩|⟨j,hj,z,g⟩
  · rcases Ze hL.1 hT q h (b:=1) (a7 1) with⟨y,hy,a8⟩|⟨j,hj,z,g⟩
    · have ad:=G.ne_of_adj (VY hL.1 ht hx hy)
      have eq:s(u,v)=s(x,y):=by
        rcases ab with rfl|rfl<;>rcases a8 with rfl|rfl
        ·exact(ad rfl).elim
        ·rfl
        ·exact Sw
        ·exact(ad rfl).elim
      exact((D2 he) (eq▸W4 ht (d:=0) hx hy)).elim
    ·exact⟨t,ht,1,j,hj,a4,z,g,Ql ⟨x,hx,ab⟩⟩
  · rcases Ze hL.1 hT q h (b:=1) (a7 1) with⟨y,hy,a8⟩|⟨k,hk,aa,ac⟩
    ·exact⟨t,ht,0,j,hj,a4,z,g,Ql ⟨y,hy,a8⟩⟩
    · have a6:Joint G C j k:=fun x a3 ag=>
        aj x ((Yk hL.1 q h x).mpr ⟨Kz z a3,Kz aa ag⟩)
      have Pt:j≠k:=by
        rintro rfl
        obtain⟨_,_,x,a3,hfx⟩:=Q6 hj;exact Bool.false_ne_true (hfx.symm.trans (a6 x a3 a3))
      have habJ:Joint G C a b/\gateVal n C a (Pi u v)=true /\
          gateVal n C b (Pi u v)=true:=by
        rcases Kk hs hj with rfl|rfl<;>rcases Kk hs hk with rfl|rfl
        ·exact(Pt rfl).elim
        ·exact⟨a6,g,ac⟩
        ·exact⟨Bn a6,ac,g⟩
        ·exact(Pt rfl).elim
      exact⟨t,ht,0,j,hj,a4,z,g,Qr ⟨habJ.1,habJ.2.1,habJ.2.2,k,hk,Pt.symm,aa⟩⟩
theorem jointAsThree (ao : IsAO2 n C) (top : TopForm G C)
    {a b : ℕ} (pair : junk G C = {a,b}) (order : InCone n C a b)
    (safe : Joint G C a b) :
    ∃ Q : Fin 3 → Finset (Fin n), ∀ x : Fin n → Bool,
      (gateVal n C a x = true ∧ gateVal n C b x = true) ↔
        ∀ k, ∃ v∈Q k, x v=true := by
  obtain ⟨d,reach⟩ := B8 ao top pair order
  have no := (Zu ao top pair reach safe).1
  have hb : b ∈ junk G C := by simp [pair]
  let Q : Fin 3 → Finset (Fin n) := ![side C a 0,side C a 1,side C b (1-d)]
  refine ⟨Q, ?_⟩
  intro x
  have first := Qv ao top pair order x
  have right := KQ ao top pair no x
  have both := QF ao (Q6 hb).1 (Q6 hb).2.1 x
  constructor
  · rintro ⟨onA,onB⟩ k
    obtain ⟨raw0,raw1⟩ := first.mp onA
    have raw2 := right.mp (both.mp onB (1-d))
    fin_cases k
    · exact raw0
    · exact raw1
    · exact raw2
  · intro h
    have onA := first.mpr ⟨h 0,h 1⟩
    refine ⟨onA,both.mpr ?_⟩
    intro k
    rcases Qn d k with rfl|rfl
    · exact Kz reach onA
    · exact right.mpr (h 2)

open CleanJoint17255

def rawGuard (C : Ck) (u v : Vertex) : Prop :=
  ∃ t∈tops graph C, ∃ d : Fin 2, ∃ j∈junk graph C,
    gateVal 11 C t (Pi u v) = true ∧ OrReaches 11 C (opnd C t d) j ∧
      gateVal 11 C j (Pi u v) = true ∧ ∃ w∈side (n:=11) C t (1-d), w=u ∨ w=v

theorem routeOrJoint (least : IsLeastAO graph C) (top : TopForm graph C)
    {a b : ℕ} (two : junk graph C = {a,b}) {u v : Vertex}
    (he : s(u,v) ∈ Ustar graph C) (no : ¬rawGuard C u v) :
    Joint graph C a b ∧ gateVal 11 C a (Pi u v)=true ∧ gateVal 11 C b (Pi u v)=true := by
  obtain ⟨t,ht,d,j,hj,ont,route,onj,alt⟩ := ZD least top two he
  rcases alt with raw | ⟨safe,ha,hb,_⟩
  · exact (no ⟨t,ht,d,j,hj,ont,route,onj,raw⟩).elim
  · exact ⟨safe,ha,hb⟩

theorem unguardedDyadBound (least : IsLeastAO graph C) (top : TopForm graph C)
    {a b : ℕ} (two : junk graph C = {a,b}) (comp : InCone 11 C a b)
    (X : Finset EdgeRow)
    (off : ∀ e∈X, s((edgeRow e).1,(edgeRow e).2) ∈ Ustar graph C)
    (no : ∀ e∈X, ¬rawGuard C (edgeRow e).1 (edgeRow e).2) :
    X.card ≤ 6 ∨ X ⊆ unpack 52489 := by
  classical
  by_cases ne : X.Nonempty
  · obtain ⟨e,he⟩ := ne
    have safe := (routeOrJoint least top two (off e he) (no e he)).1
    obtain ⟨S,rep⟩ := jointAsThree least.1 top two comp safe
    apply three_clause_bound S X
    · intro r hr k
      obtain ⟨v,hv,hits⟩ := (rep _).mp
        (routeOrJoint least top two (off r hr) (no r hr)).2 k
      exact ⟨v,hv,(K4 _ _ _).mp hits⟩
    · intro x h
      obtain ⟨ha,hb⟩ := (rep x).mpr h
      exact safe x ha hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    decide

end PEqualNP.Outside.ComparableJoint17255
