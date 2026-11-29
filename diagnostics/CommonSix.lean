import PEqualNP.Defs

namespace CommonGraph
abbrev G := Nat → Nat → Bool
def Proper (g : G) (f : Nat → Fin 5) := ∀ i j, g i j = true → f i ≠ f j
def neqEdge (g : G) (u v : Nat) : G := fun i j =>
  g i j || ((i == u && j == v) || (i == v && j == u))
def eqEdge (g : G) (u v : Nat) : G := fun i j =>
  g i j || ((i == u && g v j) || (j == u && g i v))
inductive Tree where
| leaf (q : Fin 6 → Nat)
| split (u v : Nat) (yes no : Tree)

def confirms : Tree → G → Bool
| .leaf q, g => (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide (j ≤ i) || g (q i) (q j)
| .split u v a b, g => confirms a (eqEdge g u v) && confirms b (neqEdge g u v)

end CommonGraph

namespace BoardTree
open CommonGraph
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
def masks : List Nat := [13486466033888, 412254625920, 2491351589760, 2079091355792, 8797770867208, 17765461660545, 13367429301249, 25291452884015, 7833958121508, 8661397180468, 346852278464, 152605679617, 11003974763048, 279709763743, 17601866382367, 19800889630608, 19663501007888, 552255734018, 155306803201, 2771327762722, 283484733568, 5570874687556, 661995503938, 8882026037832, 10859826315784, 13196301764104, 33535104778514, 13743895611746, 549758046575, 549760279442, 549756454258, 549806280578, 2061586934018, 2748784433410, 2748788244751, 19653774541154, 13743910028546, 13232811346536, 26426951673359, 8933486559752, 11033789924232, 23115581657988, 2405418664897, 2130563829841, 2508328124576]
def g0 (i j : Nat) : Bool := (masks.getD i 0).testBit j
def g0a : G := eqEdge g0 8 39
def g0aa : G := eqEdge g0a 15 16
def g0aaa : G := eqEdge g0aa 24 41
def g0aaaa : G := eqEdge g0aaa 1 8
def t0aaaa : Tree := (.split 2 15 (.split 2 3 (.split 7 9 (.split 1 20 (.split 1 44 (.split 13 24 (.split 1 11 (.split 0 2 (.leaf ![0,1,7,13,37,42]) (.leaf ![0,2,1,7,13,38])) (.leaf ![1,11,2,13,14,33])) (.leaf ![13,24,1,2,7,38])) (.leaf ![1,44,2,7,24,38])) (.leaf ![1,20,2,7,24,38])) (.leaf ![7,9,1,2,24,40])) (.leaf ![2,3,1,7,24,40])) (.leaf ![2,15,1,9,24,38]))
theorem ok0aaaa : confirms t0aaaa g0aaaa = true := by decide +kernel
def g0aaab : G := neqEdge g0aaa 1 8
def g0aaaba : G := eqEdge g0aaab 14 15
def t0aaaba : Tree := (.split 2 40 (.split 3 9 (.split 7 8 (.split 7 38 (.split 13 24 (.split 1 20 (.split 13 22 (.split 13 30 (.split 14 26 (.split 0 2 (.leaf ![0,3,7,13,14,42]) (.leaf ![0,2,7,13,14,43])) (.leaf ![14,26,1,7,13,17])) (.leaf ![13,30,1,7,14,19])) (.leaf ![13,22,1,7,14,33])) (.leaf ![1,20,7,13,14,33])) (.leaf ![13,24,2,3,7,14])) (.leaf ![7,38,2,3,13,14])) (.leaf ![7,8,2,3,14,24])) (.leaf ![3,9,2,8,14,24])) (.leaf ![2,40,8,9,14,24]))
theorem ok0aaaba : confirms t0aaaba g0aaaba = true := by decide +kernel
def g0aaabb : G := neqEdge g0aaab 14 15
def g0aaabba : G := eqEdge g0aaabb 3 15
def g0aaabbaa : G := eqEdge g0aaabba 1 3
def g0aaabbaaa : G := eqEdge g0aaabbaa 9 17
def g0aaabbaaaa : G := eqEdge g0aaabbaaa 1 42
def g0aaabbaaaaa : G := eqEdge g0aaabbaaaa 26 31
def g0aaabbaaaaaa : G := eqEdge g0aaabbaaaaa 26 40
def g0aaabbaaaaaaa : G := eqEdge g0aaabbaaaaaa 1 43
def g0aaabbaaaaaaaa : G := eqEdge g0aaabbaaaaaaa 1 5
def g0aaabbaaaaaaaaa : G := eqEdge g0aaabbaaaaaaaa 1 2
def t0aaabbaaaaaaaaa : Tree := (.split 14 24 (.split 4 8 (.split 7 11 (.split 7 38 (.split 4 7 (.split 0 19 (.split 0 10 (.split 0 9 (.split 0 44 (.split 4 6 (.leaf ![0,1,4,14,23,34]) (.leaf ![4,6,0,1,35,37])) (.leaf ![0,44,1,4,14,26])) (.leaf ![0,9,1,4,14,26])) (.leaf ![0,10,1,4,14,30])) (.leaf ![0,19,1,4,14,34])) (.leaf ![4,7,1,9,14,26])) (.leaf ![7,38,0,1,13,14])) (.leaf ![7,11,0,1,13,14])) (.leaf ![4,8,1,9,14,26])) (.split 9 33 (.split 12 20 (.split 14 38 (.split 0 32 (.split 0 24 (.split 8 11 (.split 0 22 (.split 0 30 (.split 4 7 (.leaf ![0,1,4,9,12,14]) (.leaf ![4,7,0,1,13,29])) (.leaf ![0,30,1,8,14,19])) (.leaf ![0,22,1,8,9,14])) (.leaf ![8,11,0,1,9,26])) (.leaf ![0,24,1,8,19,34])) (.leaf ![0,32,1,11,13,14])) (.leaf ![14,38,1,9,12,24])) (.leaf ![12,20,1,9,14,24])) (.leaf ![9,33,1,12,14,24])))
theorem ok0aaabbaaaaaaaaa : confirms t0aaabbaaaaaaaaa g0aaabbaaaaaaaaa = true := by decide +kernel
def g0aaabbaaaaaaaab : G := neqEdge g0aaabbaaaaaaaa 1 2
def t0aaabbaaaaaaaab : Tree := (.split 2 19 (.split 2 26 (.split 0 2 (.split 4 10 (.split 0 29 (.split 4 11 (.leaf ![0,1,4,13,32,38]) (.leaf ![4,11,0,1,13,14])) (.leaf ![0,29,1,4,7,13])) (.leaf ![4,10,0,1,14,30])) (.leaf ![0,2,1,11,13,14])) (.leaf ![2,26,1,8,9,24])) (.leaf ![2,19,1,8,24,34]))
theorem ok0aaabbaaaaaaaab : confirms t0aaabbaaaaaaaab g0aaabbaaaaaaaab = true := by decide +kernel
def t0aaabbaaaaaaaa : Tree := .split 1 2 t0aaabbaaaaaaaaa t0aaabbaaaaaaaab
theorem ok0aaabbaaaaaaaa : confirms t0aaabbaaaaaaaa g0aaabbaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaaaaa,ok0aaabbaaaaaaaab⟩
def g0aaabbaaaaaaab : G := neqEdge g0aaabbaaaaaaa 1 5
def t0aaabbaaaaaaab : Tree := (.split 8 12 (.split 5 14 (.split 1 2 (.split 7 11 (.split 5 24 (.split 4 8 (.split 4 44 (.split 0 4 (.split 0 10 (.split 0 20 (.split 5 6 (.split 5 25 (.split 5 29 (.split 5 32 (.split 7 9 (.leaf ![0,1,5,7,13,38]) (.leaf ![7,9,0,1,5,26])) (.leaf ![5,32,0,1,7,13])) (.leaf ![5,29,0,1,7,13])) (.leaf ![5,25,0,1,9,26])) (.leaf ![5,6,0,1,22,35])) (.leaf ![0,20,1,5,7,33])) (.leaf ![0,10,1,5,7,26])) (.leaf ![0,4,1,5,7,13])) (.leaf ![4,44,1,5,26,35])) (.leaf ![4,8,1,5,9,26])) (.leaf ![5,24,1,7,20,33])) (.leaf ![7,11,0,1,5,13])) (.leaf ![1,2,5,8,9,28])) (.leaf ![5,14,1,8,19,30])) (.leaf ![8,12,1,5,9,28]))
theorem ok0aaabbaaaaaaab : confirms t0aaabbaaaaaaab g0aaabbaaaaaaab = true := by decide +kernel
def t0aaabbaaaaaaa : Tree := .split 1 5 t0aaabbaaaaaaaa t0aaabbaaaaaaab
theorem ok0aaabbaaaaaaa : confirms t0aaabbaaaaaaa g0aaabbaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaaaa,ok0aaabbaaaaaaab⟩
def g0aaabbaaaaaab : G := neqEdge g0aaabbaaaaaa 1 43
def g0aaabbaaaaaaba : G := eqEdge g0aaabbaaaaaab 9 43
def g0aaabbaaaaaabaa : G := eqEdge g0aaabbaaaaaaba 1 5
def t0aaabbaaaaaabaa : Tree := (.split 1 2 (.split 14 24 (.split 4 8 (.split 7 11 (.split 7 38 (.split 0 26 (.split 0 19 (.split 0 37 (.split 4 6 (.leaf ![0,1,4,10,14,30]) (.leaf ![4,6,0,1,9,28])) (.leaf ![0,37,1,7,9,14])) (.leaf ![0,19,1,4,14,34])) (.leaf ![0,26,1,7,9,14])) (.leaf ![7,38,0,1,13,14])) (.leaf ![7,11,0,1,13,14])) (.leaf ![4,8,1,9,14,26])) (.split 9 33 (.split 9 13 (.split 7 8 (.split 6 7 (.split 6 11 (.leaf ![1,6,9,14,20,24]) (.leaf ![6,11,1,9,26,32])) (.leaf ![6,7,0,1,9,28])) (.leaf ![7,8,1,9,24,26])) (.leaf ![9,13,0,1,11,14])) (.leaf ![9,33,1,12,14,24]))) (.split 2 19 (.split 2 26 (.split 0 2 (.split 4 10 (.split 0 29 (.split 4 11 (.leaf ![0,1,4,13,32,38]) (.leaf ![4,11,0,1,13,14])) (.leaf ![0,29,1,4,7,13])) (.leaf ![4,10,0,1,14,30])) (.leaf ![0,2,1,11,13,14])) (.leaf ![2,26,1,8,9,24])) (.leaf ![2,19,1,8,24,34])))
theorem ok0aaabbaaaaaabaa : confirms t0aaabbaaaaaabaa g0aaabbaaaaaabaa = true := by decide +kernel
def g0aaabbaaaaaabab : G := neqEdge g0aaabbaaaaaaba 1 5
def t0aaabbaaaaaabab : Tree := (.split 0 8 (.split 0 12 (.split 0 44 (.split 1 2 (.split 5 6 (.split 5 14 (.split 5 29 (.split 5 32 (.split 0 4 (.split 0 10 (.split 5 24 (.split 5 25 (.split 7 9 (.leaf ![0,1,5,7,13,38]) (.leaf ![7,9,0,1,5,26])) (.leaf ![5,25,0,1,9,26])) (.leaf ![5,24,0,1,7,26])) (.leaf ![0,10,1,5,7,26])) (.leaf ![0,4,1,5,9,26])) (.leaf ![5,32,0,1,11,13])) (.leaf ![5,29,0,1,7,13])) (.leaf ![5,14,0,1,19,30])) (.leaf ![5,6,0,1,9,27])) (.leaf ![1,2,0,9,24,38])) (.leaf ![0,44,1,7,24,26])) (.leaf ![0,12,1,5,9,28])) (.leaf ![0,8,1,5,9,28]))
theorem ok0aaabbaaaaaabab : confirms t0aaabbaaaaaabab g0aaabbaaaaaabab = true := by decide +kernel
def t0aaabbaaaaaaba : Tree := .split 1 5 t0aaabbaaaaaabaa t0aaabbaaaaaabab
theorem ok0aaabbaaaaaaba : confirms t0aaabbaaaaaaba g0aaabbaaaaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaabaa,ok0aaabbaaaaaabab⟩
def g0aaabbaaaaaabb : G := neqEdge g0aaabbaaaaaab 9 43
def t0aaabbaaaaaabb : Tree := (.leaf ![9,43,1,8,24,26])
theorem ok0aaabbaaaaaabb : confirms t0aaabbaaaaaabb g0aaabbaaaaaabb = true := by decide +kernel
def t0aaabbaaaaaab : Tree := .split 9 43 t0aaabbaaaaaaba t0aaabbaaaaaabb
theorem ok0aaabbaaaaaab : confirms t0aaabbaaaaaab g0aaabbaaaaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaaba,ok0aaabbaaaaaabb⟩
def t0aaabbaaaaaa : Tree := .split 1 43 t0aaabbaaaaaaa t0aaabbaaaaaab
theorem ok0aaabbaaaaaa : confirms t0aaabbaaaaaa g0aaabbaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaaa,ok0aaabbaaaaaab⟩
def g0aaabbaaaaab : G := neqEdge g0aaabbaaaaa 26 40
def t0aaabbaaaaab : Tree := (.leaf ![26,40,1,8,9,24])
theorem ok0aaabbaaaaab : confirms t0aaabbaaaaab g0aaabbaaaaab = true := by decide +kernel
def t0aaabbaaaaa : Tree := .split 26 40 t0aaabbaaaaaa t0aaabbaaaaab
theorem ok0aaabbaaaaa : confirms t0aaabbaaaaa g0aaabbaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaaa,ok0aaabbaaaaab⟩
def g0aaabbaaaab : G := neqEdge g0aaabbaaaa 26 31
def t0aaabbaaaab : Tree := (.leaf ![26,31,1,8,9,24])
theorem ok0aaabbaaaab : confirms t0aaabbaaaab g0aaabbaaaab = true := by decide +kernel
def t0aaabbaaaa : Tree := .split 26 31 t0aaabbaaaaa t0aaabbaaaab
theorem ok0aaabbaaaa : confirms t0aaabbaaaa g0aaabbaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaaa,ok0aaabbaaaab⟩
def g0aaabbaaab : G := neqEdge g0aaabbaaa 1 42
def t0aaabbaaab : Tree := (.leaf ![1,42,8,9,24,26])
theorem ok0aaabbaaab : confirms t0aaabbaaab g0aaabbaaab = true := by decide +kernel
def t0aaabbaaa : Tree := .split 1 42 t0aaabbaaaa t0aaabbaaab
theorem ok0aaabbaaa : confirms t0aaabbaaa g0aaabbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaaa,ok0aaabbaaab⟩
def g0aaabbaab : G := neqEdge g0aaabbaa 9 17
def t0aaabbaab : Tree := (.leaf ![9,17,1,8,24,31])
theorem ok0aaabbaab : confirms t0aaabbaab g0aaabbaab = true := by decide +kernel
def t0aaabbaa : Tree := .split 9 17 t0aaabbaaa t0aaabbaab
theorem ok0aaabbaa : confirms t0aaabbaa g0aaabbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaaa,ok0aaabbaab⟩
def g0aaabbab : G := neqEdge g0aaabba 1 3
def g0aaabbaba : G := eqEdge g0aaabbab 1 24
def g0aaabbabaa : G := eqEdge g0aaabbaba 8 14
def g0aaabbabaaa : G := eqEdge g0aaabbabaa 9 28
def g0aaabbabaaaa : G := eqEdge g0aaabbabaaa 1 21
def g0aaabbabaaaaa : G := eqEdge g0aaabbabaaaa 3 31
def g0aaabbabaaaaaa : G := eqEdge g0aaabbabaaaaa 9 33
def t0aaabbabaaaaaa : Tree := (.split 3 29 (.split 8 25 (.split 8 38 (.split 12 17 (.split 12 20 (.split 12 22 (.split 12 40 (.split 18 19 (.split 26 36 (.split 30 34 (.split 6 8 (.split 1 11 (.split 0 3 (.leaf ![0,1,6,9,37,42]) (.leaf ![0,3,1,6,18,30])) (.leaf ![1,11,3,6,9,37])) (.split 0 1 (.split 3 5 (.split 3 6 (.split 3 26 (.split 3 32 (.split 8 37 (.split 9 13 (.split 7 8 (.split 9 27 (.leaf ![0,3,7,9,12,43]) (.leaf ![9,27,0,3,7,11])) (.leaf ![7,8,0,3,9,12])) (.leaf ![9,13,0,3,8,11])) (.leaf ![8,37,0,3,9,11])) (.leaf ![3,32,0,8,11,13])) (.leaf ![3,26,0,8,12,43])) (.leaf ![3,6,0,8,9,12])) (.leaf ![3,5,0,8,9,12])) (.leaf ![0,1,6,8,9,42]))) (.leaf ![30,34,1,3,8,18])) (.leaf ![26,36,1,8,12,43])) (.leaf ![18,19,1,3,8,34])) (.leaf ![12,40,1,3,8,9])) (.leaf ![12,22,1,3,8,9])) (.leaf ![12,20,1,3,8,9])) (.leaf ![12,17,1,3,8,9])) (.leaf ![8,38,1,3,9,20])) (.leaf ![8,25,1,3,9,22])) (.leaf ![3,29,1,8,9,22]))
theorem ok0aaabbabaaaaaa : confirms t0aaabbabaaaaaa g0aaabbabaaaaaa = true := by decide +kernel
def g0aaabbabaaaaab : G := neqEdge g0aaabbabaaaaa 9 33
def t0aaabbabaaaaab : Tree := (.leaf ![9,33,1,3,8,12])
theorem ok0aaabbabaaaaab : confirms t0aaabbabaaaaab g0aaabbabaaaaab = true := by decide +kernel
def t0aaabbabaaaaa : Tree := .split 9 33 t0aaabbabaaaaaa t0aaabbabaaaaab
theorem ok0aaabbabaaaaa : confirms t0aaabbabaaaaa g0aaabbabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbabaaaaaa,ok0aaabbabaaaaab⟩
def g0aaabbabaaaab : G := neqEdge g0aaabbabaaaa 3 31
def t0aaabbabaaaab : Tree := (.leaf ![3,31,1,8,9,17])
theorem ok0aaabbabaaaab : confirms t0aaabbabaaaab g0aaabbabaaaab = true := by decide +kernel
def t0aaabbabaaaa : Tree := .split 3 31 t0aaabbabaaaaa t0aaabbabaaaab
theorem ok0aaabbabaaaa : confirms t0aaabbabaaaa g0aaabbabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbabaaaaa,ok0aaabbabaaaab⟩
def g0aaabbabaaab : G := neqEdge g0aaabbabaaa 1 21
def t0aaabbabaaab : Tree := (.leaf ![1,21,3,8,9,40])
theorem ok0aaabbabaaab : confirms t0aaabbabaaab g0aaabbabaaab = true := by decide +kernel
def t0aaabbabaaa : Tree := .split 1 21 t0aaabbabaaaa t0aaabbabaaab
theorem ok0aaabbabaaa : confirms t0aaabbabaaa g0aaabbabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbabaaaa,ok0aaabbabaaab⟩
def g0aaabbabaab : G := neqEdge g0aaabbabaa 9 28
def t0aaabbabaab : Tree := (.leaf ![9,28,1,3,8,12])
theorem ok0aaabbabaab : confirms t0aaabbabaab g0aaabbabaab = true := by decide +kernel
def t0aaabbabaa : Tree := .split 9 28 t0aaabbabaaa t0aaabbabaab
theorem ok0aaabbabaa : confirms t0aaabbabaa g0aaabbabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbabaaa,ok0aaabbabaab⟩
def g0aaabbabab : G := neqEdge g0aaabbaba 8 14
def t0aaabbabab : Tree := (.leaf ![8,14,1,3,19,30])
theorem ok0aaabbabab : confirms t0aaabbabab g0aaabbabab = true := by decide +kernel
def t0aaabbaba : Tree := .split 8 14 t0aaabbabaa t0aaabbabab
theorem ok0aaabbaba : confirms t0aaabbaba g0aaabbaba = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbabaa,ok0aaabbabab⟩
def g0aaabbabb : G := neqEdge g0aaabbab 1 24
def t0aaabbabb : Tree := (.leaf ![1,24,3,8,19,34])
theorem ok0aaabbabb : confirms t0aaabbabb g0aaabbabb = true := by decide +kernel
def t0aaabbab : Tree := .split 1 24 t0aaabbaba t0aaabbabb
theorem ok0aaabbab : confirms t0aaabbab g0aaabbab = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaba,ok0aaabbabb⟩
def t0aaabba : Tree := .split 1 3 t0aaabbaa t0aaabbab
theorem ok0aaabba : confirms t0aaabba g0aaabba = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbaa,ok0aaabbab⟩
def g0aaabbb : G := neqEdge g0aaabb 3 15
def g0aaabbba : G := eqEdge g0aaabbb 3 9
def g0aaabbbaa : G := eqEdge g0aaabbba 7 8
def g0aaabbbaaa : G := eqEdge g0aaabbbaa 7 14
def g0aaabbbaaaa : G := eqEdge g0aaabbbaaa 3 33
def g0aaabbbaaaaa : G := eqEdge g0aaabbbaaaa 1 4
def g0aaabbbaaaaaa : G := eqEdge g0aaabbbaaaaa 7 38
def g0aaabbbaaaaaaa : G := eqEdge g0aaabbbaaaaaa 12 20
def g0aaabbbaaaaaaaa : G := eqEdge g0aaabbbaaaaaaa 12 40
def g0aaabbbaaaaaaaaa : G := eqEdge g0aaabbbaaaaaaaa 13 22
def g0aaabbbaaaaaaaaaa : G := eqEdge g0aaabbbaaaaaaaaa 1 11
def g0aaabbbaaaaaaaaaaa : G := eqEdge g0aaabbbaaaaaaaaaa 15 29
def g0aaabbbaaaaaaaaaaaa : G := eqEdge g0aaabbbaaaaaaaaaaa 6 7
def t0aaabbbaaaaaaaaaaaa : Tree := (.split 1 24 (.split 1 5 (.split 2 12 (.leaf ![1,2,3,6,13,15]) (.leaf ![2,12,1,3,6,28])) (.leaf ![1,5,3,6,12,28])) (.leaf ![1,24,3,6,15,37]))
theorem ok0aaabbbaaaaaaaaaaaa : confirms t0aaabbbaaaaaaaaaaaa g0aaabbbaaaaaaaaaaaa = true := by decide +kernel
def g0aaabbbaaaaaaaaaaab : G := neqEdge g0aaabbbaaaaaaaaaaa 6 7
def t0aaabbbaaaaaaaaaaab : Tree := (.split 7 37 (.split 7 25 (.split 1 24 (.split 1 5 (.split 2 12 (.leaf ![1,2,3,7,13,15]) (.leaf ![2,12,1,3,7,28])) (.leaf ![1,5,3,7,12,28])) (.split 1 2 (.split 1 12 (.split 0 3 (.split 0 17 (.leaf ![0,1,7,24,26,43]) (.leaf ![0,17,1,7,15,24])) (.leaf ![0,3,1,5,7,28])) (.leaf ![1,12,3,7,15,24])) (.leaf ![1,2,3,7,24,34]))) (.split 1 25 (.split 10 19 (.split 13 23 (.split 0 3 (.split 0 36 (.split 0 30 (.split 1 2 (.leaf ![0,1,7,10,15,24]) (.leaf ![1,2,0,7,13,34])) (.leaf ![0,30,1,7,10,15])) (.leaf ![0,36,1,7,13,43])) (.leaf ![0,3,1,7,13,34])) (.leaf ![13,23,1,3,7,15])) (.leaf ![10,19,1,7,15,30])) (.leaf ![1,25,3,7,13,15]))) (.split 1 24 (.split 1 5 (.split 2 12 (.leaf ![1,2,3,7,13,15]) (.leaf ![2,12,1,3,7,28])) (.leaf ![1,5,3,7,12,28])) (.leaf ![1,24,3,7,15,37])))
theorem ok0aaabbbaaaaaaaaaaab : confirms t0aaabbbaaaaaaaaaaab g0aaabbbaaaaaaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaaaaaaa : Tree := .split 6 7 t0aaabbbaaaaaaaaaaaa t0aaabbbaaaaaaaaaaab
theorem ok0aaabbbaaaaaaaaaaa : confirms t0aaabbbaaaaaaaaaaa g0aaabbbaaaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaaaaaaa,ok0aaabbbaaaaaaaaaaab⟩
def g0aaabbbaaaaaaaaaab : G := neqEdge g0aaabbbaaaaaaaaaa 15 29
def t0aaabbbaaaaaaaaaab : Tree := (.leaf ![15,29,1,3,7,13])
theorem ok0aaabbbaaaaaaaaaab : confirms t0aaabbbaaaaaaaaaab g0aaabbbaaaaaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaaaaaa : Tree := .split 15 29 t0aaabbbaaaaaaaaaaa t0aaabbbaaaaaaaaaab
theorem ok0aaabbbaaaaaaaaaa : confirms t0aaabbbaaaaaaaaaa g0aaabbbaaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaaaaaa,ok0aaabbbaaaaaaaaaab⟩
def g0aaabbbaaaaaaaaab : G := neqEdge g0aaabbbaaaaaaaaa 1 11
def t0aaabbbaaaaaaaaab : Tree := (.leaf ![1,11,3,7,13,15])
theorem ok0aaabbbaaaaaaaaab : confirms t0aaabbbaaaaaaaaab g0aaabbbaaaaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaaaaa : Tree := .split 1 11 t0aaabbbaaaaaaaaaa t0aaabbbaaaaaaaaab
theorem ok0aaabbbaaaaaaaaa : confirms t0aaabbbaaaaaaaaa g0aaabbbaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaaaaa,ok0aaabbbaaaaaaaaab⟩
def g0aaabbbaaaaaaaab : G := neqEdge g0aaabbbaaaaaaaa 13 22
def t0aaabbbaaaaaaaab : Tree := (.leaf ![13,22,1,3,7,29])
theorem ok0aaabbbaaaaaaaab : confirms t0aaabbbaaaaaaaab g0aaabbbaaaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaaaa : Tree := .split 13 22 t0aaabbbaaaaaaaaa t0aaabbbaaaaaaaab
theorem ok0aaabbbaaaaaaaa : confirms t0aaabbbaaaaaaaa g0aaabbbaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaaaa,ok0aaabbbaaaaaaaab⟩
def g0aaabbbaaaaaaab : G := neqEdge g0aaabbbaaaaaaa 12 40
def t0aaabbbaaaaaaab : Tree := (.leaf ![12,40,3,7,15,24])
theorem ok0aaabbbaaaaaaab : confirms t0aaabbbaaaaaaab g0aaabbbaaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaaa : Tree := .split 12 40 t0aaabbbaaaaaaaa t0aaabbbaaaaaaab
theorem ok0aaabbbaaaaaaa : confirms t0aaabbbaaaaaaa g0aaabbbaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaaa,ok0aaabbbaaaaaaab⟩
def g0aaabbbaaaaaab : G := neqEdge g0aaabbbaaaaaa 12 20
def t0aaabbbaaaaaab : Tree := (.leaf ![12,20,3,7,15,24])
theorem ok0aaabbbaaaaaab : confirms t0aaabbbaaaaaab g0aaabbbaaaaaab = true := by decide +kernel
def t0aaabbbaaaaaa : Tree := .split 12 20 t0aaabbbaaaaaaa t0aaabbbaaaaaab
theorem ok0aaabbbaaaaaa : confirms t0aaabbbaaaaaa g0aaabbbaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaaa,ok0aaabbbaaaaaab⟩
def g0aaabbbaaaaab : G := neqEdge g0aaabbbaaaaa 7 38
def t0aaabbbaaaaab : Tree := (.leaf ![7,38,3,15,20,24])
theorem ok0aaabbbaaaaab : confirms t0aaabbbaaaaab g0aaabbbaaaaab = true := by decide +kernel
def t0aaabbbaaaaa : Tree := .split 7 38 t0aaabbbaaaaaa t0aaabbbaaaaab
theorem ok0aaabbbaaaaa : confirms t0aaabbbaaaaa g0aaabbbaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaaa,ok0aaabbbaaaaab⟩
def g0aaabbbaaaab : G := neqEdge g0aaabbbaaaa 1 4
def t0aaabbbaaaab : Tree := (.leaf ![1,4,3,7,13,29])
theorem ok0aaabbbaaaab : confirms t0aaabbbaaaab g0aaabbbaaaab = true := by decide +kernel
def t0aaabbbaaaa : Tree := .split 1 4 t0aaabbbaaaaa t0aaabbbaaaab
theorem ok0aaabbbaaaa : confirms t0aaabbbaaaa g0aaabbbaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaaa,ok0aaabbbaaaab⟩
def g0aaabbbaaab : G := neqEdge g0aaabbbaaa 3 33
def t0aaabbbaaab : Tree := (.leaf ![3,33,7,12,15,24])
theorem ok0aaabbbaaab : confirms t0aaabbbaaab g0aaabbbaaab = true := by decide +kernel
def t0aaabbbaaa : Tree := .split 3 33 t0aaabbbaaaa t0aaabbbaaab
theorem ok0aaabbbaaa : confirms t0aaabbbaaa g0aaabbbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaaa,ok0aaabbbaaab⟩
def g0aaabbbaab : G := neqEdge g0aaabbbaa 7 14
def t0aaabbbaab : Tree := (.split 1 15 (.split 1 2 (.split 3 17 (.split 1 42 (.split 0 3 (.split 0 19 (.split 0 10 (.split 0 44 (.split 1 43 (.split 4 7 (.split 4 11 (.split 1 5 (.split 4 6 (.split 0 21 (.split 4 18 (.split 4 38 (.split 13 23 (.split 13 24 (.leaf ![0,1,4,13,32,37]) (.leaf ![13,24,0,1,4,34])) (.leaf ![13,23,0,1,4,14])) (.leaf ![4,38,0,1,13,32])) (.leaf ![4,18,0,1,24,34])) (.leaf ![0,21,1,4,32,40])) (.leaf ![4,6,0,1,35,37])) (.leaf ![1,5,0,4,35,37])) (.leaf ![4,11,0,1,13,14])) (.leaf ![4,7,0,1,13,14])) (.leaf ![1,43,0,7,24,26])) (.leaf ![0,44,1,7,24,26])) (.leaf ![0,10,1,7,14,30])) (.leaf ![0,19,1,7,24,34])) (.leaf ![0,3,1,7,13,14])) (.leaf ![1,42,3,7,24,26])) (.leaf ![3,17,1,7,24,31])) (.leaf ![1,2,3,7,13,14])) (.leaf ![1,15,7,14,19,30]))
theorem ok0aaabbbaab : confirms t0aaabbbaab g0aaabbbaab = true := by decide +kernel
def t0aaabbbaa : Tree := .split 7 14 t0aaabbbaaa t0aaabbbaab
theorem ok0aaabbbaa : confirms t0aaabbbaa g0aaabbbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaaa,ok0aaabbbaab⟩
def g0aaabbbab : G := neqEdge g0aaabbba 7 8
def t0aaabbbab : Tree := (.leaf ![7,8,3,15,24,40])
theorem ok0aaabbbab : confirms t0aaabbbab g0aaabbbab = true := by decide +kernel
def t0aaabbba : Tree := .split 7 8 t0aaabbbaa t0aaabbbab
theorem ok0aaabbba : confirms t0aaabbba g0aaabbba = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbbaa,ok0aaabbbab⟩
def g0aaabbbb : G := neqEdge g0aaabbb 3 9
def t0aaabbbb : Tree := (.leaf ![3,9,8,15,24,40])
theorem ok0aaabbbb : confirms t0aaabbbb g0aaabbbb = true := by decide +kernel
def t0aaabbb : Tree := .split 3 9 t0aaabbba t0aaabbbb
theorem ok0aaabbb : confirms t0aaabbb g0aaabbb = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabbba,ok0aaabbbb⟩
def t0aaabb : Tree := .split 3 15 t0aaabba t0aaabbb
theorem ok0aaabb : confirms t0aaabb g0aaabb = true := Bool.and_eq_true_iff.mpr ⟨ok0aaabba,ok0aaabbb⟩
def t0aaab : Tree := .split 14 15 t0aaaba t0aaabb
theorem ok0aaab : confirms t0aaab g0aaab = true := Bool.and_eq_true_iff.mpr ⟨ok0aaaba,ok0aaabb⟩
def t0aaa : Tree := .split 1 8 t0aaaa t0aaab
theorem ok0aaa : confirms t0aaa g0aaa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaaa,ok0aaab⟩
def g0aab : G := neqEdge g0aa 24 41
def t0aab : Tree := (.leaf ![24,41,8,9,15,40])
theorem ok0aab : confirms t0aab g0aab = true := by decide +kernel
def t0aa : Tree := .split 24 41 t0aaa t0aab
theorem ok0aa : confirms t0aa g0aa = true := Bool.and_eq_true_iff.mpr ⟨ok0aaa,ok0aab⟩
def g0ab : G := neqEdge g0a 15 16
def g0aba : G := eqEdge g0ab 1 8
def t0aba : Tree := (.split 14 16 (.split 2 3 (.split 7 9 (.split 7 14 (.split 1 12 (.split 5 15 (.split 13 24 (.split 13 41 (.split 0 33 (.split 0 2 (.leaf ![0,5,7,11,13,37]) (.leaf ![0,2,1,7,13,38])) (.leaf ![0,33,5,7,11,13])) (.leaf ![13,41,1,2,7,40])) (.leaf ![13,24,1,2,7,38])) (.leaf ![5,15,1,7,19,30])) (.leaf ![1,12,7,15,33,41])) (.leaf ![7,14,1,2,13,38])) (.leaf ![7,9,1,2,40,41])) (.leaf ![2,3,1,13,14,38])) (.split 14 15 (.split 2 3 (.split 1 12 (.split 7 9 (.split 1 4 (.split 13 24 (.split 13 41 (.split 1 11 (.split 0 2 (.leaf ![0,1,7,13,37,42]) (.leaf ![0,2,1,7,13,14])) (.leaf ![1,11,13,14,16,33])) (.leaf ![13,41,1,2,7,14])) (.leaf ![13,24,1,2,7,38])) (.leaf ![1,4,2,7,13,14])) (.leaf ![7,9,1,2,14,41])) (.leaf ![1,12,2,9,14,41])) (.leaf ![2,3,1,7,13,14])) (.leaf ![14,15,1,16,19,30])))
theorem ok0aba : confirms t0aba g0aba = true := by decide +kernel
def g0abb : G := neqEdge g0ab 1 8
def g0abba : G := eqEdge g0abb 14 16
def g0abbaa : G := eqEdge g0abba 1 15
def g0abbaaa : G := eqEdge g0abbaa 9 14
def t0abbaaa : Tree := (.split 1 5 (.split 1 24 (.split 0 3 (.split 0 29 (.split 0 33 (.leaf ![0,1,8,9,40,41]) (.leaf ![0,33,1,8,9,22])) (.leaf ![0,29,1,4,9,13])) (.leaf ![0,3,1,9,13,38])) (.leaf ![1,24,8,9,17,31])) (.leaf ![1,5,8,9,19,30]))
theorem ok0abbaaa : confirms t0abbaaa g0abbaaa = true := by decide +kernel
def g0abbaab : G := neqEdge g0abbaa 9 14
def g0abbaaba : G := eqEdge g0abbaab 3 9
def g0abbaabaa : G := eqEdge g0abbaaba 1 2
def g0abbaabaaa : G := eqEdge g0abbaabaa 3 19
def g0abbaabaaaa : G := eqEdge g0abbaabaaa 4 7
def g0abbaabaaaaa : G := eqEdge g0abbaabaaaa 3 10
def g0abbaabaaaaaa : G := eqEdge g0abbaabaaaaa 4 8
def g0abbaabaaaaaaa : G := eqEdge g0abbaabaaaaaa 4 38
def g0abbaabaaaaaaaa : G := eqEdge g0abbaabaaaaaaa 13 30
def g0abbaabaaaaaaaaa : G := eqEdge g0abbaabaaaaaaaa 14 29
def g0abbaabaaaaaaaaaa : G := eqEdge g0abbaabaaaaaaaaa 14 32
def g0abbaabaaaaaaaaaaa : G := eqEdge g0abbaabaaaaaaaaaa 20 22
def g0abbaabaaaaaaaaaaaa : G := eqEdge g0abbaabaaaaaaaaaaa 4 6
def t0abbaabaaaaaaaaaaaa : Tree := (.split 13 23 (.split 13 41 (.split 1 40 (.split 1 37 (.leaf ![1,3,4,13,36,42]) (.leaf ![1,37,3,4,14,24])) (.leaf ![1,40,3,4,13,14])) (.leaf ![13,41,1,3,4,34])) (.leaf ![13,23,1,3,4,14]))
theorem ok0abbaabaaaaaaaaaaaa : confirms t0abbaabaaaaaaaaaaaa g0abbaabaaaaaaaaaaaa = true := by decide +kernel
def g0abbaabaaaaaaaaaaab : G := neqEdge g0abbaabaaaaaaaaaaa 4 6
def t0abbaabaaaaaaaaaaab : Tree := (.split 1 6 (.split 0 3 (.split 0 26 (.split 1 24 (.split 4 11 (.split 4 18 (.split 4 23 (.split 13 17 (.split 1 5 (.split 13 37 (.split 13 36 (.split 0 20 (.split 4 12 (.split 13 33 (.leaf ![0,1,4,13,41,42]) (.leaf ![13,33,0,1,4,14])) (.leaf ![4,12,0,1,14,33])) (.leaf ![0,20,1,4,13,14])) (.leaf ![13,36,0,1,4,42])) (.leaf ![13,37,0,1,4,14])) (.leaf ![1,5,0,4,13,28])) (.leaf ![13,17,0,1,4,14])) (.leaf ![4,23,0,1,36,43])) (.leaf ![4,18,0,1,14,37])) (.leaf ![4,11,0,1,13,14])) (.leaf ![1,24,0,4,14,17])) (.leaf ![0,26,1,4,41,42])) (.leaf ![0,3,1,4,13,14])) (.split 6 14 (.split 3 17 (.split 1 42 (.split 0 3 (.leaf ![0,4,6,24,40,43]) (.leaf ![0,3,1,4,6,13])) (.leaf ![1,42,3,4,26,41])) (.leaf ![3,17,1,4,6,28])) (.leaf ![6,14,1,3,4,13])))
theorem ok0abbaabaaaaaaaaaaab : confirms t0abbaabaaaaaaaaaaab g0abbaabaaaaaaaaaaab = true := by decide +kernel
def t0abbaabaaaaaaaaaaa : Tree := .split 4 6 t0abbaabaaaaaaaaaaaa t0abbaabaaaaaaaaaaab
theorem ok0abbaabaaaaaaaaaaa : confirms t0abbaabaaaaaaaaaaa g0abbaabaaaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaaaaaaa,ok0abbaabaaaaaaaaaaab⟩
def g0abbaabaaaaaaaaaab : G := neqEdge g0abbaabaaaaaaaaaa 20 22
def t0abbaabaaaaaaaaaab : Tree := (.leaf ![20,22,1,4,14,33])
theorem ok0abbaabaaaaaaaaaab : confirms t0abbaabaaaaaaaaaab g0abbaabaaaaaaaaaab = true := by decide +kernel
def t0abbaabaaaaaaaaaa : Tree := .split 20 22 t0abbaabaaaaaaaaaaa t0abbaabaaaaaaaaaab
theorem ok0abbaabaaaaaaaaaa : confirms t0abbaabaaaaaaaaaa g0abbaabaaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaaaaaa,ok0abbaabaaaaaaaaaab⟩
def g0abbaabaaaaaaaaab : G := neqEdge g0abbaabaaaaaaaaa 14 32
def t0abbaabaaaaaaaaab : Tree := (.leaf ![14,32,1,3,4,13])
theorem ok0abbaabaaaaaaaaab : confirms t0abbaabaaaaaaaaab g0abbaabaaaaaaaaab = true := by decide +kernel
def t0abbaabaaaaaaaaa : Tree := .split 14 32 t0abbaabaaaaaaaaaa t0abbaabaaaaaaaaab
theorem ok0abbaabaaaaaaaaa : confirms t0abbaabaaaaaaaaa g0abbaabaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaaaaa,ok0abbaabaaaaaaaaab⟩
def g0abbaabaaaaaaaab : G := neqEdge g0abbaabaaaaaaaa 14 29
def t0abbaabaaaaaaaab : Tree := (.leaf ![14,29,1,3,4,13])
theorem ok0abbaabaaaaaaaab : confirms t0abbaabaaaaaaaab g0abbaabaaaaaaaab = true := by decide +kernel
def t0abbaabaaaaaaaa : Tree := .split 14 29 t0abbaabaaaaaaaaa t0abbaabaaaaaaaab
theorem ok0abbaabaaaaaaaa : confirms t0abbaabaaaaaaaa g0abbaabaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaaaa,ok0abbaabaaaaaaaab⟩
def g0abbaabaaaaaaab : G := neqEdge g0abbaabaaaaaaa 13 30
def t0abbaabaaaaaaab : Tree := (.leaf ![13,30,1,3,4,14])
theorem ok0abbaabaaaaaaab : confirms t0abbaabaaaaaaab g0abbaabaaaaaaab = true := by decide +kernel
def t0abbaabaaaaaaa : Tree := .split 13 30 t0abbaabaaaaaaaa t0abbaabaaaaaaab
theorem ok0abbaabaaaaaaa : confirms t0abbaabaaaaaaa g0abbaabaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaaa,ok0abbaabaaaaaaab⟩
def g0abbaabaaaaaab : G := neqEdge g0abbaabaaaaaa 4 38
def t0abbaabaaaaaab : Tree := (.leaf ![4,38,1,3,13,14])
theorem ok0abbaabaaaaaab : confirms t0abbaabaaaaaab g0abbaabaaaaaab = true := by decide +kernel
def t0abbaabaaaaaa : Tree := .split 4 38 t0abbaabaaaaaaa t0abbaabaaaaaab
theorem ok0abbaabaaaaaa : confirms t0abbaabaaaaaa g0abbaabaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaaa,ok0abbaabaaaaaab⟩
def g0abbaabaaaaab : G := neqEdge g0abbaabaaaaa 4 8
def t0abbaabaaaaab : Tree := (.leaf ![4,8,1,3,14,30])
theorem ok0abbaabaaaaab : confirms t0abbaabaaaaab g0abbaabaaaaab = true := by decide +kernel
def t0abbaabaaaaa : Tree := .split 4 8 t0abbaabaaaaaa t0abbaabaaaaab
theorem ok0abbaabaaaaa : confirms t0abbaabaaaaa g0abbaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaaa,ok0abbaabaaaaab⟩
def g0abbaabaaaab : G := neqEdge g0abbaabaaaa 3 10
def t0abbaabaaaab : Tree := (.leaf ![3,10,1,4,14,30])
theorem ok0abbaabaaaab : confirms t0abbaabaaaab g0abbaabaaaab = true := by decide +kernel
def t0abbaabaaaa : Tree := .split 3 10 t0abbaabaaaaa t0abbaabaaaab
theorem ok0abbaabaaaa : confirms t0abbaabaaaa g0abbaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaaa,ok0abbaabaaaab⟩
def g0abbaabaaab : G := neqEdge g0abbaabaaa 4 7
def t0abbaabaaab : Tree := (.leaf ![4,7,1,3,13,29])
theorem ok0abbaabaaab : confirms t0abbaabaaab g0abbaabaaab = true := by decide +kernel
def t0abbaabaaa : Tree := .split 4 7 t0abbaabaaaa t0abbaabaaab
theorem ok0abbaabaaa : confirms t0abbaabaaa g0abbaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaaa,ok0abbaabaaab⟩
def g0abbaabaab : G := neqEdge g0abbaabaa 3 19
def t0abbaabaab : Tree := (.leaf ![3,19,1,8,34,41])
theorem ok0abbaabaab : confirms t0abbaabaab g0abbaabaab = true := by decide +kernel
def t0abbaabaa : Tree := .split 3 19 t0abbaabaaa t0abbaabaab
theorem ok0abbaabaa : confirms t0abbaabaa g0abbaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaaa,ok0abbaabaab⟩
def g0abbaabab : G := neqEdge g0abbaaba 1 2
def t0abbaabab : Tree := (.leaf ![1,2,3,8,34,41])
theorem ok0abbaabab : confirms t0abbaabab g0abbaabab = true := by decide +kernel
def t0abbaaba : Tree := .split 1 2 t0abbaabaa t0abbaabab
theorem ok0abbaaba : confirms t0abbaaba g0abbaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaabaa,ok0abbaabab⟩
def g0abbaabb : G := neqEdge g0abbaab 3 9
def t0abbaabb : Tree := (.leaf ![3,9,8,14,24,40])
theorem ok0abbaabb : confirms t0abbaabb g0abbaabb = true := by decide +kernel
def t0abbaab : Tree := .split 3 9 t0abbaaba t0abbaabb
theorem ok0abbaab : confirms t0abbaab g0abbaab = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaaba,ok0abbaabb⟩
def t0abbaa : Tree := .split 9 14 t0abbaaa t0abbaab
theorem ok0abbaa : confirms t0abbaa g0abbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaaa,ok0abbaab⟩
def g0abbab : G := neqEdge g0abba 1 15
def t0abbab : Tree := (.leaf ![1,15,8,14,19,30])
theorem ok0abbab : confirms t0abbab g0abbab = true := by decide +kernel
def t0abba : Tree := .split 1 15 t0abbaa t0abbab
theorem ok0abba : confirms t0abba g0abba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbaa,ok0abbab⟩
def g0abbb : G := neqEdge g0abb 14 16
def g0abbba : G := eqEdge g0abbb 14 15
def g0abbbaa : G := eqEdge g0abbba 1 16
def g0abbbaaa : G := eqEdge g0abbbaa 1 3
def g0abbbaaaa : G := eqEdge g0abbbaaa 1 9
def t0abbbaaaa : Tree := (.split 2 19 (.split 2 33 (.split 2 44 (.split 2 42 (.split 0 1 (.split 5 6 (.leaf ![0,2,5,8,22,35]) (.leaf ![5,6,0,2,35,37])) (.leaf ![0,1,2,7,13,14])) (.leaf ![2,42,1,8,26,41])) (.leaf ![2,44,1,7,14,41])) (.leaf ![2,33,1,8,14,41])) (.leaf ![2,19,1,8,14,41]))
theorem ok0abbbaaaa : confirms t0abbbaaaa g0abbbaaaa = true := by decide +kernel
def g0abbbaaab : G := neqEdge g0abbbaaa 1 9
def g0abbbaaaba : G := eqEdge g0abbbaaab 9 17
def g0abbbaaabaa : G := eqEdge g0abbbaaaba 31 40
def g0abbbaaabaaa : G := eqEdge g0abbbaaabaa 1 43
def g0abbbaaabaaaa : G := eqEdge g0abbbaaabaaa 7 11
def g0abbbaaabaaaaa : G := eqEdge g0abbbaaabaaaa 1 5
def g0abbbaaabaaaaaa : G := eqEdge g0abbbaaabaaaaa 1 41
def t0abbbaaabaaaaaa : Tree := (.split 0 2 (.split 0 26 (.split 4 7 (.split 0 37 (.split 0 31 (.split 0 30 (.split 4 8 (.split 4 25 (.split 0 23 (.leaf ![0,1,4,21,36,42]) (.leaf ![0,23,1,4,9,14])) (.leaf ![4,25,0,1,9,42])) (.leaf ![4,8,0,1,9,14])) (.leaf ![0,30,1,4,10,14])) (.leaf ![0,31,1,8,9,24])) (.leaf ![0,37,1,4,9,42])) (.leaf ![4,7,0,1,13,14])) (.leaf ![0,26,1,8,9,42])) (.leaf ![0,2,1,7,13,14]))
theorem ok0abbbaaabaaaaaa : confirms t0abbbaaabaaaaaa g0abbbaaabaaaaaa = true := by decide +kernel
def g0abbbaaabaaaaab : G := neqEdge g0abbbaaabaaaaa 1 41
def t0abbbaaabaaaaab : Tree := (.split 1 2 (.split 1 42 (.split 7 8 (.split 7 12 (.split 9 19 (.split 4 7 (.split 9 10 (.split 9 33 (.split 4 38 (.split 9 44 (.split 4 6 (.split 9 21 (.split 14 24 (.leaf ![1,4,9,14,31,41]) (.leaf ![14,24,1,4,9,20])) (.leaf ![9,21,1,4,31,32])) (.leaf ![4,6,1,9,22,35])) (.leaf ![9,44,1,4,14,41])) (.leaf ![4,38,1,9,20,24])) (.leaf ![9,33,1,4,14,41])) (.leaf ![9,10,1,4,14,30])) (.leaf ![4,7,1,9,14,30])) (.leaf ![9,19,1,7,14,41])) (.leaf ![7,12,1,9,14,41])) (.leaf ![7,8,1,14,33,41])) (.leaf ![1,42,8,9,26,41])) (.leaf ![1,2,8,9,14,41]))
theorem ok0abbbaaabaaaaab : confirms t0abbbaaabaaaaab g0abbbaaabaaaaab = true := by decide +kernel
def t0abbbaaabaaaaa : Tree := .split 1 41 t0abbbaaabaaaaaa t0abbbaaabaaaaab
theorem ok0abbbaaabaaaaa : confirms t0abbbaaabaaaaa g0abbbaaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaaaaaa,ok0abbbaaabaaaaab⟩
def g0abbbaaabaaaab : G := neqEdge g0abbbaaabaaaa 1 5
def t0abbbaaabaaaab : Tree := (.split 5 14 (.split 1 2 (.split 1 42 (.split 5 26 (.split 5 31 (.split 0 32 (.split 0 9 (.leaf ![0,1,5,8,19,41]) (.leaf ![0,9,1,5,8,28])) (.leaf ![0,32,1,5,7,13])) (.leaf ![5,31,1,8,9,41])) (.leaf ![5,26,1,8,9,41])) (.leaf ![1,42,8,9,26,41])) (.leaf ![1,2,5,8,9,28])) (.leaf ![5,14,1,8,19,30]))
theorem ok0abbbaaabaaaab : confirms t0abbbaaabaaaab g0abbbaaabaaaab = true := by decide +kernel
def t0abbbaaabaaaa : Tree := .split 1 5 t0abbbaaabaaaaa t0abbbaaabaaaab
theorem ok0abbbaaabaaaa : confirms t0abbbaaabaaaa g0abbbaaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaaaaa,ok0abbbaaabaaaab⟩
def g0abbbaaabaaab : G := neqEdge g0abbbaaabaaa 7 11
def t0abbbaaabaaab : Tree := (.leaf ![7,11,0,1,13,14])
theorem ok0abbbaaabaaab : confirms t0abbbaaabaaab g0abbbaaabaaab = true := by decide +kernel
def t0abbbaaabaaa : Tree := .split 7 11 t0abbbaaabaaaa t0abbbaaabaaab
theorem ok0abbbaaabaaa : confirms t0abbbaaabaaa g0abbbaaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaaaa,ok0abbbaaabaaab⟩
def g0abbbaaabaab : G := neqEdge g0abbbaaabaa 1 43
def g0abbbaaabaaba : G := eqEdge g0abbbaaabaab 9 43
def g0abbbaaabaabaa : G := eqEdge g0abbbaaabaaba 1 41
def t0abbbaaabaabaa : Tree := (.split 14 28 (.split 1 5 (.split 0 2 (.split 0 26 (.split 0 27 (.split 0 36 (.split 0 33 (.split 1 6 (.split 4 7 (.split 0 30 (.split 4 8 (.split 4 11 (.split 0 37 (.split 0 31 (.split 4 12 (.split 4 23 (.leaf ![0,1,4,9,25,42]) (.leaf ![4,23,0,1,9,14])) (.leaf ![4,12,0,1,9,14])) (.leaf ![0,31,1,4,9,24])) (.leaf ![0,37,1,4,9,42])) (.leaf ![4,11,0,1,13,14])) (.leaf ![4,8,0,1,9,14])) (.leaf ![0,30,1,4,10,14])) (.leaf ![4,7,0,1,13,14])) (.leaf ![1,6,0,9,14,23])) (.leaf ![0,33,1,8,14,22])) (.leaf ![0,36,1,8,9,42])) (.leaf ![0,27,1,8,9,42])) (.leaf ![0,26,1,8,9,42])) (.leaf ![0,2,1,7,13,14])) (.leaf ![1,5,8,14,19,30])) (.leaf ![14,28,1,2,8,9]))
theorem ok0abbbaaabaabaa : confirms t0abbbaaabaabaa g0abbbaaabaabaa = true := by decide +kernel
def g0abbbaaabaabab : G := neqEdge g0abbbaaabaaba 1 41
def t0abbbaaabaabab : Tree := (.split 1 2 (.split 1 42 (.split 7 11 (.split 7 8 (.split 0 41 (.split 0 20 (.leaf ![0,1,7,9,24,31]) (.leaf ![0,20,1,7,14,33])) (.leaf ![0,41,1,7,9,14])) (.leaf ![7,8,1,14,33,41])) (.leaf ![7,11,0,1,13,14])) (.leaf ![1,42,8,9,26,41])) (.leaf ![1,2,8,9,14,41]))
theorem ok0abbbaaabaabab : confirms t0abbbaaabaabab g0abbbaaabaabab = true := by decide +kernel
def t0abbbaaabaaba : Tree := .split 1 41 t0abbbaaabaabaa t0abbbaaabaabab
theorem ok0abbbaaabaaba : confirms t0abbbaaabaaba g0abbbaaabaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaabaa,ok0abbbaaabaabab⟩
def g0abbbaaabaabb : G := neqEdge g0abbbaaabaab 9 43
def t0abbbaaabaabb : Tree := (.leaf ![9,43,1,8,24,31])
theorem ok0abbbaaabaabb : confirms t0abbbaaabaabb g0abbbaaabaabb = true := by decide +kernel
def t0abbbaaabaab : Tree := .split 9 43 t0abbbaaabaaba t0abbbaaabaabb
theorem ok0abbbaaabaab : confirms t0abbbaaabaab g0abbbaaabaab = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaaba,ok0abbbaaabaabb⟩
def t0abbbaaabaa : Tree := .split 1 43 t0abbbaaabaaa t0abbbaaabaab
theorem ok0abbbaaabaa : confirms t0abbbaaabaa g0abbbaaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaaa,ok0abbbaaabaab⟩
def g0abbbaaabab : G := neqEdge g0abbbaaaba 31 40
def t0abbbaaabab : Tree := (.leaf ![31,40,1,8,9,24])
theorem ok0abbbaaabab : confirms t0abbbaaabab g0abbbaaabab = true := by decide +kernel
def t0abbbaaaba : Tree := .split 31 40 t0abbbaaabaa t0abbbaaabab
theorem ok0abbbaaaba : confirms t0abbbaaaba g0abbbaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaabaa,ok0abbbaaabab⟩
def g0abbbaaabb : G := neqEdge g0abbbaaab 9 17
def t0abbbaaabb : Tree := (.leaf ![9,17,1,8,24,31])
theorem ok0abbbaaabb : confirms t0abbbaaabb g0abbbaaabb = true := by decide +kernel
def t0abbbaaab : Tree := .split 9 17 t0abbbaaaba t0abbbaaabb
theorem ok0abbbaaab : confirms t0abbbaaab g0abbbaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaaba,ok0abbbaaabb⟩
def t0abbbaaa : Tree := .split 1 9 t0abbbaaaa t0abbbaaab
theorem ok0abbbaaa : confirms t0abbbaaa g0abbbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaaa,ok0abbbaaab⟩
def g0abbbaab : G := neqEdge g0abbbaa 1 3
def g0abbbaaba : G := eqEdge g0abbbaab 4 7
def g0abbbaabaa : G := eqEdge g0abbbaaba 4 8
def g0abbbaabaaa : G := eqEdge g0abbbaabaa 10 19
def g0abbbaabaaaa : G := eqEdge g0abbbaabaaa 20 22
def g0abbbaabaaaaa : G := eqEdge g0abbbaabaaaa 4 38
def g0abbbaabaaaaaa : G := eqEdge g0abbbaabaaaaa 1 9
def t0abbbaabaaaaaa : Tree := (.split 2 3 (.split 2 10 (.split 2 17 (.split 2 33 (.split 2 42 (.split 0 1 (.split 2 43 (.split 2 44 (.split 4 6 (.leaf ![0,2,4,5,35,37]) (.leaf ![4,6,0,2,20,35])) (.leaf ![2,44,0,4,14,41])) (.leaf ![2,43,0,4,24,40])) (.leaf ![0,1,2,4,5,28])) (.leaf ![2,42,1,4,26,41])) (.leaf ![2,33,1,4,14,41])) (.leaf ![2,17,1,4,24,31])) (.leaf ![2,10,1,4,14,41])) (.leaf ![2,3,1,4,13,14]))
theorem ok0abbbaabaaaaaa : confirms t0abbbaabaaaaaa g0abbbaabaaaaaa = true := by decide +kernel
def g0abbbaabaaaaab : G := neqEdge g0abbbaabaaaaa 1 9
def t0abbbaabaaaaab : Tree := (.split 3 9 (.split 1 2 (.split 3 10 (.split 3 17 (.split 1 42 (.split 0 3 (.split 0 33 (.split 0 44 (.split 1 43 (.split 4 6 (.split 0 21 (.split 1 5 (.split 4 11 (.split 4 12 (.split 4 18 (.split 13 20 (.split 13 23 (.split 13 30 (.split 13 31 (.split 13 37 (.split 13 40 (.leaf ![0,1,4,13,14,41]) (.leaf ![13,40,0,1,4,24])) (.leaf ![13,37,0,1,4,24])) (.leaf ![13,31,0,1,4,24])) (.leaf ![13,30,0,1,4,14])) (.leaf ![13,23,0,1,4,14])) (.leaf ![13,20,0,1,4,14])) (.leaf ![4,18,0,1,24,37])) (.leaf ![4,12,0,1,14,41])) (.leaf ![4,11,0,1,13,14])) (.leaf ![1,5,0,4,35,37])) (.leaf ![0,21,1,4,32,40])) (.leaf ![4,6,0,1,20,35])) (.leaf ![1,43,0,4,24,40])) (.leaf ![0,44,1,4,14,41])) (.leaf ![0,33,1,4,14,41])) (.leaf ![0,3,1,4,13,14])) (.leaf ![1,42,3,4,26,41])) (.leaf ![3,17,1,4,24,31])) (.leaf ![3,10,1,4,14,41])) (.leaf ![1,2,3,4,13,14])) (.leaf ![3,9,1,4,24,40]))
theorem ok0abbbaabaaaaab : confirms t0abbbaabaaaaab g0abbbaabaaaaab = true := by decide +kernel
def t0abbbaabaaaaa : Tree := .split 1 9 t0abbbaabaaaaaa t0abbbaabaaaaab
theorem ok0abbbaabaaaaa : confirms t0abbbaabaaaaa g0abbbaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaabaaaaaa,ok0abbbaabaaaaab⟩
def g0abbbaabaaaab : G := neqEdge g0abbbaabaaaa 4 38
def t0abbbaabaaaab : Tree := (.split 3 20 (.split 3 32 (.split 3 30 (.split 3 44 (.split 1 41 (.split 2 3 (.leaf ![1,2,4,9,24,38]) (.leaf ![2,3,1,4,13,14])) (.leaf ![1,41,3,4,10,14])) (.leaf ![3,44,1,4,35,38])) (.leaf ![3,30,1,4,10,14])) (.leaf ![3,32,1,4,13,38])) (.leaf ![3,20,1,4,24,38]))
theorem ok0abbbaabaaaab : confirms t0abbbaabaaaab g0abbbaabaaaab = true := by decide +kernel
def t0abbbaabaaaa : Tree := .split 4 38 t0abbbaabaaaaa t0abbbaabaaaab
theorem ok0abbbaabaaaa : confirms t0abbbaabaaaa g0abbbaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaabaaaaa,ok0abbbaabaaaab⟩
def g0abbbaabaaab : G := neqEdge g0abbbaabaaa 20 22
def t0abbbaabaaab : Tree := (.leaf ![20,22,1,4,14,33])
theorem ok0abbbaabaaab : confirms t0abbbaabaaab g0abbbaabaaab = true := by decide +kernel
def t0abbbaabaaa : Tree := .split 20 22 t0abbbaabaaaa t0abbbaabaaab
theorem ok0abbbaabaaa : confirms t0abbbaabaaa g0abbbaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaabaaaa,ok0abbbaabaaab⟩
def g0abbbaabaab : G := neqEdge g0abbbaabaa 10 19
def t0abbbaabaab : Tree := (.leaf ![10,19,1,4,14,30])
theorem ok0abbbaabaab : confirms t0abbbaabaab g0abbbaabaab = true := by decide +kernel
def t0abbbaabaa : Tree := .split 10 19 t0abbbaabaaa t0abbbaabaab
theorem ok0abbbaabaa : confirms t0abbbaabaa g0abbbaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaabaaa,ok0abbbaabaab⟩
def g0abbbaabab : G := neqEdge g0abbbaaba 4 8
def t0abbbaabab : Tree := (.leaf ![4,8,2,9,14,41])
theorem ok0abbbaabab : confirms t0abbbaabab g0abbbaabab = true := by decide +kernel
def t0abbbaaba : Tree := .split 4 8 t0abbbaabaa t0abbbaabab
theorem ok0abbbaaba : confirms t0abbbaaba g0abbbaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaabaa,ok0abbbaabab⟩
def g0abbbaabb : G := neqEdge g0abbbaab 4 7
def t0abbbaabb : Tree := (.leaf ![4,7,1,3,13,14])
theorem ok0abbbaabb : confirms t0abbbaabb g0abbbaabb = true := by decide +kernel
def t0abbbaab : Tree := .split 4 7 t0abbbaaba t0abbbaabb
theorem ok0abbbaab : confirms t0abbbaab g0abbbaab = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaba,ok0abbbaabb⟩
def t0abbbaa : Tree := .split 1 3 t0abbbaaa t0abbbaab
theorem ok0abbbaa : confirms t0abbbaa g0abbbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaaa,ok0abbbaab⟩
def g0abbbab : G := neqEdge g0abbba 1 16
def t0abbbab : Tree := (.leaf ![1,16,8,14,19,30])
theorem ok0abbbab : confirms t0abbbab g0abbbab = true := by decide +kernel
def t0abbba : Tree := .split 1 16 t0abbbaa t0abbbab
theorem ok0abbba : confirms t0abbba g0abbba = true := Bool.and_eq_true_iff.mpr ⟨ok0abbbaa,ok0abbbab⟩
def g0abbbb : G := neqEdge g0abbb 14 15
def t0abbbb : Tree := (.split 4 10 (.split 4 19 (.split 8 14 (.split 4 12 (.split 4 11 (.split 4 20 (.split 4 22 (.split 7 8 (.split 7 38 (.split 9 33 (.split 1 24 (.split 1 15 (.split 3 29 (.split 3 16 (.split 3 31 (.split 3 32 (.split 3 41 (.split 1 2 (.split 3 43 (.split 0 1 (.leaf ![0,3,7,21,36,42]) (.leaf ![0,1,3,4,7,13])) (.leaf ![3,43,1,4,7,26])) (.leaf ![1,2,3,7,21,28])) (.leaf ![3,41,1,4,7,9])) (.leaf ![3,32,1,4,7,13])) (.leaf ![3,31,1,4,7,9])) (.leaf ![3,16,1,4,7,9])) (.leaf ![3,29,1,4,7,13])) (.leaf ![1,15,4,7,9,16])) (.leaf ![1,24,4,7,9,31])) (.leaf ![9,33,4,7,15,41])) (.leaf ![7,38,1,4,13,32])) (.leaf ![7,8,1,4,13,29])) (.leaf ![4,22,8,15,16,33])) (.leaf ![4,20,8,15,16,33])) (.leaf ![4,11,8,15,16,33])) (.leaf ![4,12,8,9,15,41])) (.leaf ![8,14,4,15,16,30])) (.leaf ![4,19,14,15,16,30])) (.leaf ![4,10,14,15,16,30]))
theorem ok0abbbb : confirms t0abbbb g0abbbb = true := by decide +kernel
def t0abbb : Tree := .split 14 15 t0abbba t0abbbb
theorem ok0abbb : confirms t0abbb g0abbb = true := Bool.and_eq_true_iff.mpr ⟨ok0abbba,ok0abbbb⟩
def t0abb : Tree := .split 14 16 t0abba t0abbb
theorem ok0abb : confirms t0abb g0abb = true := Bool.and_eq_true_iff.mpr ⟨ok0abba,ok0abbb⟩
def t0ab : Tree := .split 1 8 t0aba t0abb
theorem ok0ab : confirms t0ab g0ab = true := Bool.and_eq_true_iff.mpr ⟨ok0aba,ok0abb⟩
def t0a : Tree := .split 15 16 t0aa t0ab
theorem ok0a : confirms t0a g0a = true := Bool.and_eq_true_iff.mpr ⟨ok0aa,ok0ab⟩
def g0b : G := neqEdge g0 8 39
def g0ba : G := eqEdge g0b 1 8
def g0baa : G := eqEdge g0ba 14 15
def g0baaa : G := eqEdge g0baa 13 41
def g0baaaa : G := eqEdge g0baaa 14 16
def t0baaaa : Tree := (.split 1 3 (.split 1 9 (.split 2 40 (.split 7 38 (.split 13 24 (.split 12 39 (.split 5 14 (.split 5 26 (.split 0 1 (.leaf ![0,2,5,7,13,43]) (.leaf ![0,1,5,7,13,42])) (.leaf ![5,26,1,12,13,17])) (.leaf ![5,14,1,12,19,30])) (.leaf ![12,39,1,13,14,33])) (.leaf ![13,24,1,2,7,14])) (.leaf ![7,38,1,2,13,14])) (.leaf ![2,40,1,7,13,14])) (.leaf ![1,9,2,13,14,38])) (.leaf ![1,3,7,13,14,40]))
theorem ok0baaaa : confirms t0baaaa g0baaaa = true := by decide +kernel
def g0baaab : G := neqEdge g0baaa 14 16
def g0baaaba : G := eqEdge g0baaab 3 9
def g0baaabaa : G := eqEdge g0baaaba 1 3
def g0baaabaaa : G := eqEdge g0baaabaa 1 16
def g0baaabaaaa : G := eqEdge g0baaabaaa 2 44
def g0baaabaaaaa : G := eqEdge g0baaabaaaa 11 12
def g0baaabaaaaaa : G := eqEdge g0baaabaaaaa 1 43
def t0baaabaaaaaa : Tree := (.split 0 2 (.split 0 33 (.split 6 39 (.split 0 36 (.split 6 13 (.leaf ![0,1,6,7,10,14]) (.leaf ![6,13,0,1,26,42])) (.leaf ![0,36,1,6,21,42])) (.leaf ![6,39,0,1,22,35])) (.leaf ![0,33,1,11,13,14])) (.leaf ![0,2,1,7,13,14]))
theorem ok0baaabaaaaaa : confirms t0baaabaaaaaa g0baaabaaaaaa = true := by decide +kernel
def g0baaabaaaaab : G := neqEdge g0baaabaaaaa 1 43
def g0baaabaaaaaba : G := eqEdge g0baaabaaaaab 0 1
def t0baaabaaaaaba : Tree := (.split 13 39 (.split 4 19 (.split 11 22 (.split 5 6 (.split 5 13 (.split 2 10 (.split 2 4 (.split 2 11 (.split 2 23 (.split 2 24 (.leaf ![0,2,5,21,32,40]) (.leaf ![2,24,0,5,37,43])) (.leaf ![2,23,0,5,36,43])) (.leaf ![2,11,0,5,36,43])) (.leaf ![2,4,0,5,14,30])) (.leaf ![2,10,0,5,7,14])) (.leaf ![5,13,0,11,27,43])) (.leaf ![5,6,0,11,35,37])) (.leaf ![11,22,0,13,14,33])) (.leaf ![4,19,0,13,14,30])) (.split 32 34 (.split 11 39 (.split 5 14 (.split 5 32 (.split 2 40 (.split 7 38 (.split 13 22 (.leaf ![0,2,5,7,13,35]) (.leaf ![13,22,0,5,11,33])) (.leaf ![7,38,0,2,5,13])) (.leaf ![2,40,0,5,7,13])) (.leaf ![5,32,0,11,13,19])) (.leaf ![5,14,0,11,19,30])) (.split 11 19 (.split 14 39 (.split 2 4 (.leaf ![0,2,7,13,14,29]) (.leaf ![2,4,0,13,14,26])) (.leaf ![14,39,0,11,13,33])) (.leaf ![11,19,0,13,32,39]))) (.leaf ![32,34,0,13,19,39])))
theorem ok0baaabaaaaaba : confirms t0baaabaaaaaba g0baaabaaaaaba = true := by decide +kernel
def g0baaabaaaaabb : G := neqEdge g0baaabaaaaab 0 1
def t0baaabaaaaabb : Tree := (.split 0 2 (.split 0 33 (.split 7 11 (.split 7 26 (.split 0 4 (.split 0 17 (.split 0 27 (.split 5 39 (.split 0 37 (.split 0 40 (.split 5 13 (.leaf ![0,1,5,24,38,43]) (.leaf ![5,13,0,1,7,29])) (.leaf ![0,40,1,7,13,32])) (.leaf ![0,37,1,5,7,43])) (.leaf ![5,39,0,1,7,28])) (.leaf ![0,27,1,7,39,43])) (.leaf ![0,17,1,7,28,39])) (.leaf ![0,4,1,7,13,14])) (.leaf ![7,26,0,1,13,42])) (.leaf ![7,11,0,1,13,14])) (.leaf ![0,33,1,11,13,14])) (.leaf ![0,2,1,7,13,14]))
theorem ok0baaabaaaaabb : confirms t0baaabaaaaabb g0baaabaaaaabb = true := by decide +kernel
def t0baaabaaaaab : Tree := .split 0 1 t0baaabaaaaaba t0baaabaaaaabb
theorem ok0baaabaaaaab : confirms t0baaabaaaaab g0baaabaaaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaaaaaba,ok0baaabaaaaabb⟩
def t0baaabaaaaa : Tree := .split 1 43 t0baaabaaaaaa t0baaabaaaaab
theorem ok0baaabaaaaa : confirms t0baaabaaaaa g0baaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaaaaaa,ok0baaabaaaaab⟩
def g0baaabaaaab : G := neqEdge g0baaabaaaa 11 12
def t0baaabaaaab : Tree := (.leaf ![11,12,1,13,14,33])
theorem ok0baaabaaaab : confirms t0baaabaaaab g0baaabaaaab = true := by decide +kernel
def t0baaabaaaa : Tree := .split 11 12 t0baaabaaaaa t0baaabaaaab
theorem ok0baaabaaaa : confirms t0baaabaaaa g0baaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaaaaa,ok0baaabaaaab⟩
def g0baaabaaab : G := neqEdge g0baaabaaa 2 44
def t0baaabaaab : Tree := (.leaf ![2,44,1,7,13,14])
theorem ok0baaabaaab : confirms t0baaabaaab g0baaabaaab = true := by decide +kernel
def t0baaabaaa : Tree := .split 2 44 t0baaabaaaa t0baaabaaab
theorem ok0baaabaaa : confirms t0baaabaaa g0baaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaaaa,ok0baaabaaab⟩
def g0baaabaab : G := neqEdge g0baaabaa 1 16
def t0baaabaab : Tree := (.split 4 19 (.split 12 22 (.split 13 16 (.split 4 12 (.split 4 17 (.split 13 31 (.split 14 39 (.split 2 4 (.leaf ![1,2,7,13,14,29]) (.leaf ![2,4,1,13,14,34])) (.leaf ![14,39,1,4,13,30])) (.leaf ![13,31,1,4,24,39])) (.leaf ![4,17,1,13,26,39])) (.leaf ![4,12,1,13,29,39])) (.leaf ![13,16,1,12,14,33])) (.leaf ![12,22,1,14,16,33])) (.leaf ![4,19,1,14,16,30]))
theorem ok0baaabaab : confirms t0baaabaab g0baaabaab = true := by decide +kernel
def t0baaabaa : Tree := .split 1 16 t0baaabaaa t0baaabaab
theorem ok0baaabaa : confirms t0baaabaa g0baaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaaa,ok0baaabaab⟩
def g0baaabab : G := neqEdge g0baaaba 1 3
def t0baaabab : Tree := (.leaf ![1,3,2,7,13,14])
theorem ok0baaabab : confirms t0baaabab g0baaabab = true := by decide +kernel
def t0baaaba : Tree := .split 1 3 t0baaabaa t0baaabab
theorem ok0baaaba : confirms t0baaaba g0baaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabaa,ok0baaabab⟩
def g0baaabb : G := neqEdge g0baaab 3 9
def g0baaabba : G := eqEdge g0baaabb 4 12
def g0baaabbaa : G := eqEdge g0baaabba 1 9
def t0baaabbaa : Tree := (.split 2 3 (.split 2 33 (.split 4 7 (.split 14 40 (.split 4 24 (.split 2 17 (.split 2 42 (.split 0 1 (.split 2 32 (.split 2 43 (.split 4 11 (.split 4 19 (.split 13 39 (.split 0 16 (.split 2 30 (.split 2 35 (.leaf ![0,2,4,13,14,44]) (.leaf ![2,35,0,13,14,22])) (.leaf ![2,30,0,4,13,14])) (.leaf ![0,16,2,4,13,14])) (.leaf ![13,39,0,2,4,26])) (.leaf ![4,19,0,2,13,14])) (.leaf ![4,11,0,2,13,14])) (.leaf ![2,43,0,4,26,39])) (.leaf ![2,32,0,11,13,14])) (.leaf ![0,1,2,4,13,14])) (.leaf ![2,42,1,4,13,26])) (.leaf ![2,17,1,4,28,39])) (.leaf ![4,24,2,14,16,20])) (.leaf ![14,40,1,2,4,13])) (.leaf ![4,7,1,2,13,14])) (.leaf ![2,33,1,4,13,14])) (.leaf ![2,3,1,7,13,14]))
theorem ok0baaabbaa : confirms t0baaabbaa g0baaabbaa = true := by decide +kernel
def g0baaabbab : G := neqEdge g0baaabba 1 9
def g0baaabbaba : G := eqEdge g0baaabbab 7 9
def g0baaabbabaa : G := eqEdge g0baaabbaba 14 38
def g0baaabbabaaa : G := eqEdge g0baaabbabaa 14 39
def t0baaabbabaaa : Tree := (.split 1 4 (.split 2 3 (.split 2 19 (.split 2 29 (.split 2 33 (.split 1 11 (.split 0 2 (.split 5 42 (.split 5 14 (.leaf ![0,5,16,18,24,37]) (.leaf ![5,14,0,1,7,13])) (.leaf ![5,42,0,1,7,37])) (.leaf ![0,2,1,7,13,14])) (.leaf ![1,11,2,13,14,32])) (.leaf ![2,33,1,14,16,22])) (.leaf ![2,29,1,7,13,14])) (.leaf ![2,19,1,13,14,34])) (.leaf ![2,3,1,7,13,14])) (.leaf ![1,4,7,13,14,29]))
theorem ok0baaabbabaaa : confirms t0baaabbabaaa g0baaabbabaaa = true := by decide +kernel
def g0baaabbabaab : G := neqEdge g0baaabbabaa 14 39
def t0baaabbabaab : Tree := (.split 1 16 (.split 1 3 (.split 2 4 (.split 2 11 (.split 0 1 (.split 2 19 (.split 2 22 (.split 2 10 (.split 2 24 (.split 2 44 (.split 5 6 (.split 2 42 (.split 5 39 (.leaf ![0,2,5,14,21,32]) (.leaf ![5,39,0,2,27,43])) (.leaf ![2,42,0,5,7,37])) (.leaf ![5,6,0,2,35,37])) (.leaf ![2,44,0,7,13,14])) (.leaf ![2,24,0,7,14,39])) (.leaf ![2,10,0,7,25,31])) (.leaf ![2,22,0,14,33,39])) (.leaf ![2,19,0,13,14,32])) (.leaf ![0,1,2,7,13,14])) (.leaf ![2,11,1,13,14,33])) (.leaf ![2,4,1,7,13,14])) (.leaf ![1,3,4,7,13,14])) (.leaf ![1,16,14,19,30,39]))
theorem ok0baaabbabaab : confirms t0baaabbabaab g0baaabbabaab = true := by decide +kernel
def t0baaabbabaa : Tree := .split 14 39 t0baaabbabaaa t0baaabbabaab
theorem ok0baaabbabaa : confirms t0baaabbabaa g0baaabbabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabbabaaa,ok0baaabbabaab⟩
def g0baaabbabab : G := neqEdge g0baaabbaba 14 38
def t0baaabbabab : Tree := (.leaf ![14,38,1,2,7,13])
theorem ok0baaabbabab : confirms t0baaabbabab g0baaabbabab = true := by decide +kernel
def t0baaabbaba : Tree := .split 14 38 t0baaabbabaa t0baaabbabab
theorem ok0baaabbaba : confirms t0baaabbaba g0baaabbaba = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabbabaa,ok0baaabbabab⟩
def g0baaabbabb : G := neqEdge g0baaabbab 7 9
def t0baaabbabb : Tree := (.leaf ![7,9,1,2,13,14])
theorem ok0baaabbabb : confirms t0baaabbabb g0baaabbabb = true := by decide +kernel
def t0baaabbab : Tree := .split 7 9 t0baaabbaba t0baaabbabb
theorem ok0baaabbab : confirms t0baaabbab g0baaabbab = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabbaba,ok0baaabbabb⟩
def t0baaabba : Tree := .split 1 9 t0baaabbaa t0baaabbab
theorem ok0baaabba : confirms t0baaabba g0baaabba = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabbaa,ok0baaabbab⟩
def g0baaabbb : G := neqEdge g0baaabb 4 12
def t0baaabbb : Tree := (.leaf ![4,12,3,9,13,14])
theorem ok0baaabbb : confirms t0baaabbb g0baaabbb = true := by decide +kernel
def t0baaabb : Tree := .split 4 12 t0baaabba t0baaabbb
theorem ok0baaabb : confirms t0baaabb g0baaabb = true := Bool.and_eq_true_iff.mpr ⟨ok0baaabba,ok0baaabbb⟩
def t0baaab : Tree := .split 3 9 t0baaaba t0baaabb
theorem ok0baaab : confirms t0baaab g0baaab = true := Bool.and_eq_true_iff.mpr ⟨ok0baaaba,ok0baaabb⟩
def t0baaa : Tree := .split 14 16 t0baaaa t0baaab
theorem ok0baaa : confirms t0baaa g0baaa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaaa,ok0baaab⟩
def g0baab : G := neqEdge g0baa 13 41
def t0baab : Tree := (.leaf ![13,41,1,2,7,14])
theorem ok0baab : confirms t0baab g0baab = true := by decide +kernel
def t0baa : Tree := .split 13 41 t0baaa t0baab
theorem ok0baa : confirms t0baa g0baa = true := Bool.and_eq_true_iff.mpr ⟨ok0baaa,ok0baab⟩
def g0bab : G := neqEdge g0ba 14 15
def g0baba : G := eqEdge g0bab 14 16
def g0babaa : G := eqEdge g0baba 15 39
def g0babaaa : G := eqEdge g0babaa 15 38
def t0babaaa : Tree := (.split 2 19 (.split 2 29 (.split 1 4 (.split 2 3 (.split 1 12 (.split 2 33 (.split 0 2 (.split 1 11 (.split 5 42 (.split 5 15 (.leaf ![0,5,14,18,24,37]) (.leaf ![5,15,0,1,7,41])) (.leaf ![5,42,0,1,9,37])) (.leaf ![1,11,0,13,14,15])) (.leaf ![0,2,11,13,14,15])) (.leaf ![2,33,1,14,15,22])) (.leaf ![1,12,2,9,15,41])) (.leaf ![2,3,1,7,13,15])) (.leaf ![1,4,2,13,14,15])) (.leaf ![2,29,1,7,13,15])) (.leaf ![2,19,1,15,34,41]))
theorem ok0babaaa : confirms t0babaaa g0babaaa = true := by decide +kernel
def g0babaab : G := neqEdge g0babaa 15 38
def g0babaaba : G := eqEdge g0babaab 3 20
def g0babaabaa : G := eqEdge g0babaaba 15 40
def g0babaabaaa : G := eqEdge g0babaabaa 5 15
def g0babaabaaaa : G := eqEdge g0babaabaaa 3 18
def g0babaabaaaaa : G := eqEdge g0babaabaaaa 0 24
def g0babaabaaaaaa : G := eqEdge g0babaabaaaaa 3 11
def g0babaabaaaaaaa : G := eqEdge g0babaabaaaaaa 5 13
def g0babaabaaaaaaaa : G := eqEdge g0babaabaaaaaaa 2 19
def g0babaabaaaaaaaaa : G := eqEdge g0babaabaaaaaaaa 7 34
def t0babaabaaaaaaaaa : Tree := (.split 14 32 (.split 30 38 (.split 0 4 (.split 29 31 (.split 30 37 (.split 5 42 (.split 0 1 (.split 0 12 (.split 2 3 (.split 0 25 (.split 2 6 (.leaf ![0,2,5,7,10,29]) (.leaf ![2,6,0,5,21,28])) (.leaf ![0,25,2,5,9,29])) (.leaf ![2,3,0,5,14,30])) (.leaf ![0,12,3,5,14,33])) (.split 0 2 (.split 1 3 (.split 7 17 (.leaf ![0,1,5,7,26,41]) (.leaf ![7,17,0,1,5,29])) (.leaf ![1,3,0,5,7,29])) (.leaf ![0,2,1,5,14,30]))) (.split 2 42 (.split 0 1 (.split 0 12 (.split 2 3 (.split 2 22 (.split 5 6 (.split 7 9 (.split 7 14 (.leaf ![0,2,5,7,33,41]) (.leaf ![7,14,0,2,5,30])) (.leaf ![7,9,0,2,5,29])) (.leaf ![5,6,0,2,30,35])) (.leaf ![2,22,0,5,14,33])) (.leaf ![2,3,0,5,14,30])) (.leaf ![0,12,3,5,14,33])) (.leaf ![0,1,2,5,14,30])) (.leaf ![2,42,1,5,7,41]))) (.leaf ![30,37,0,3,5,14])) (.leaf ![29,31,0,3,5,7])) (.leaf ![0,4,3,5,14,30])) (.leaf ![30,38,1,2,5,14])) (.leaf ![14,32,1,2,5,38]))
theorem ok0babaabaaaaaaaaa : confirms t0babaabaaaaaaaaa g0babaabaaaaaaaaa = true := by decide +kernel
def g0babaabaaaaaaaab : G := neqEdge g0babaabaaaaaaaa 7 34
def t0babaabaaaaaaaab : Tree := (.leaf ![7,34,1,2,5,41])
theorem ok0babaabaaaaaaaab : confirms t0babaabaaaaaaaab g0babaabaaaaaaaab = true := by decide +kernel
def t0babaabaaaaaaaa : Tree := .split 7 34 t0babaabaaaaaaaaa t0babaabaaaaaaaab
theorem ok0babaabaaaaaaaa : confirms t0babaabaaaaaaaa g0babaabaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaaaaaaa,ok0babaabaaaaaaaab⟩
def g0babaabaaaaaaab : G := neqEdge g0babaabaaaaaaa 2 19
def t0babaabaaaaaaab : Tree := (.leaf ![2,19,1,5,34,41])
theorem ok0babaabaaaaaaab : confirms t0babaabaaaaaaab g0babaabaaaaaaab = true := by decide +kernel
def t0babaabaaaaaaa : Tree := .split 2 19 t0babaabaaaaaaaa t0babaabaaaaaaab
theorem ok0babaabaaaaaaa : confirms t0babaabaaaaaaa g0babaabaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaaaaaa,ok0babaabaaaaaaab⟩
def g0babaabaaaaaab : G := neqEdge g0babaabaaaaaa 5 13
def t0babaabaaaaaab : Tree := (.leaf ![5,13,0,3,14,38])
theorem ok0babaabaaaaaab : confirms t0babaabaaaaaab g0babaabaaaaaab = true := by decide +kernel
def t0babaabaaaaaa : Tree := .split 5 13 t0babaabaaaaaaa t0babaabaaaaaab
theorem ok0babaabaaaaaa : confirms t0babaabaaaaaa g0babaabaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaaaaa,ok0babaabaaaaaab⟩
def g0babaabaaaaab : G := neqEdge g0babaabaaaaa 3 11
def t0babaabaaaaab : Tree := (.leaf ![3,11,0,5,14,37])
theorem ok0babaabaaaaab : confirms t0babaabaaaaab g0babaabaaaaab = true := by decide +kernel
def t0babaabaaaaa : Tree := .split 3 11 t0babaabaaaaaa t0babaabaaaaab
theorem ok0babaabaaaaa : confirms t0babaabaaaaa g0babaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaaaa,ok0babaabaaaaab⟩
def g0babaabaaaab : G := neqEdge g0babaabaaaa 0 24
def t0babaabaaaab : Tree := (.leaf ![0,24,3,5,14,38])
theorem ok0babaabaaaab : confirms t0babaabaaaab g0babaabaaaab = true := by decide +kernel
def t0babaabaaaa : Tree := .split 0 24 t0babaabaaaaa t0babaabaaaab
theorem ok0babaabaaaa : confirms t0babaabaaaa g0babaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaaa,ok0babaabaaaab⟩
def g0babaabaaab : G := neqEdge g0babaabaaa 3 18
def t0babaabaaab : Tree := (.leaf ![3,18,5,14,24,37])
theorem ok0babaabaaab : confirms t0babaabaaab g0babaabaaab = true := by decide +kernel
def t0babaabaaa : Tree := .split 3 18 t0babaabaaaa t0babaabaaab
theorem ok0babaabaaa : confirms t0babaabaaa g0babaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaaa,ok0babaabaaab⟩
def g0babaabaab : G := neqEdge g0babaabaa 5 15
def t0babaabaab : Tree := (.split 5 14 (.split 1 44 (.split 3 9 (.split 1 3 (.split 4 19 (.split 5 31 (.split 5 41 (.split 4 17 (.split 4 12 (.split 4 22 (.split 4 23 (.split 4 38 (.split 1 10 (.split 2 15 (.split 4 7 (.split 2 42 (.split 0 1 (.leaf ![0,2,5,18,24,37]) (.leaf ![0,1,2,4,5,13])) (.leaf ![2,42,1,4,5,26])) (.leaf ![4,7,1,2,5,13])) (.leaf ![2,15,1,4,5,28])) (.leaf ![1,10,4,5,15,30])) (.leaf ![4,38,1,5,15,24])) (.leaf ![4,23,1,5,15,34])) (.leaf ![4,22,1,5,15,33])) (.leaf ![4,12,1,5,15,28])) (.leaf ![4,17,1,5,15,26])) (.leaf ![5,41,1,12,15,33])) (.leaf ![5,31,1,15,17,24])) (.leaf ![4,19,1,5,15,30])) (.leaf ![1,3,2,5,7,13])) (.leaf ![3,9,5,15,24,38])) (.leaf ![1,44,5,15,35,38])) (.leaf ![5,14,1,15,19,30]))
theorem ok0babaabaab : confirms t0babaabaab g0babaabaab = true := by decide +kernel
def t0babaabaa : Tree := .split 5 15 t0babaabaaa t0babaabaab
theorem ok0babaabaa : confirms t0babaabaa g0babaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaaa,ok0babaabaab⟩
def g0babaabab : G := neqEdge g0babaaba 15 40
def t0babaabab : Tree := (.split 38 40 (.split 1 44 (.split 2 15 (.split 1 3 (.split 4 7 (.leaf ![1,2,4,13,14,38]) (.leaf ![4,7,1,2,13,29])) (.leaf ![1,3,2,7,13,38])) (.leaf ![2,15,1,7,38,41])) (.leaf ![1,44,7,15,38,41])) (.leaf ![38,40,3,14,15,24]))
theorem ok0babaabab : confirms t0babaabab g0babaabab = true := by decide +kernel
def t0babaaba : Tree := .split 15 40 t0babaabaa t0babaabab
theorem ok0babaaba : confirms t0babaaba g0babaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0babaabaa,ok0babaabab⟩
def g0babaabb : G := neqEdge g0babaab 3 20
def t0babaabb : Tree := (.leaf ![3,20,14,15,24,38])
theorem ok0babaabb : confirms t0babaabb g0babaabb = true := by decide +kernel
def t0babaab : Tree := .split 3 20 t0babaaba t0babaabb
theorem ok0babaab : confirms t0babaab g0babaab = true := Bool.and_eq_true_iff.mpr ⟨ok0babaaba,ok0babaabb⟩
def t0babaa : Tree := .split 15 38 t0babaaa t0babaab
theorem ok0babaa : confirms t0babaa g0babaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babaaa,ok0babaab⟩
def g0babab : G := neqEdge g0baba 15 39
def t0babab : Tree := (.leaf ![15,39,1,14,19,30])
theorem ok0babab : confirms t0babab g0babab = true := by decide +kernel
def t0baba : Tree := .split 15 39 t0babaa t0babab
theorem ok0baba : confirms t0baba g0baba = true := Bool.and_eq_true_iff.mpr ⟨ok0babaa,ok0babab⟩
def g0babb : G := neqEdge g0bab 14 16
def g0babba : G := eqEdge g0babb 15 16
def g0babbaa : G := eqEdge g0babba 14 39
def g0babbaaa : G := eqEdge g0babbaa 14 38
def g0babbaaaa : G := eqEdge g0babbaaa 7 14
def t0babbaaaa : Tree := (.split 1 9 (.leaf ![1,7,12,15,33,41]) (.leaf ![1,9,7,15,40,41]))
theorem ok0babbaaaa : confirms t0babbaaaa g0babbaaaa = true := by decide +kernel
def g0babbaaab : G := neqEdge g0babbaaa 7 14
def g0babbaaaba : G := eqEdge g0babbaaab 2 29
def g0babbaaabaa : G := eqEdge g0babbaaaba 14 41
def g0babbaaabaaa : G := eqEdge g0babbaaabaa 5 14
def g0babbaaabaaaa : G := eqEdge g0babbaaabaaa 9 18
def g0babbaaabaaaaa : G := eqEdge g0babbaaabaaaa 37 40
def g0babbaaabaaaaaa : G := eqEdge g0babbaaabaaaaa 15 42
def g0babbaaabaaaaaaa : G := eqEdge g0babbaaabaaaaaa 33 36
def g0babbaaabaaaaaaaa : G := eqEdge g0babbaaabaaaaaaa 5 6
def g0babbaaabaaaaaaaaa : G := eqEdge g0babbaaabaaaaaaaa 15 43
def g0babbaaabaaaaaaaaaa : G := eqEdge g0babbaaabaaaaaaaaa 15 31
def t0babbaaabaaaaaaaaaa : Tree := (.split 3 15 (.split 0 1 (.split 0 23 (.split 0 24 (.split 2 3 (.split 2 32 (.split 7 9 (.split 0 4 (.split 7 11 (.leaf ![0,2,5,7,20,33]) (.leaf ![7,11,0,2,5,13])) (.leaf ![0,4,2,5,7,13])) (.leaf ![7,9,0,2,5,37])) (.leaf ![2,32,0,5,11,13])) (.leaf ![2,3,0,5,7,13])) (.leaf ![0,24,3,5,9,37])) (.leaf ![0,23,3,5,9,34])) (.leaf ![0,1,3,5,7,13])) (.split 1 3 (.split 1 9 (.split 0 2 (.split 0 26 (.split 0 24 (.leaf ![0,1,5,7,15,37]) (.leaf ![0,24,1,5,15,17])) (.leaf ![0,26,1,4,5,15])) (.leaf ![0,2,1,5,7,13])) (.leaf ![1,9,5,15,24,37])) (.leaf ![1,3,5,7,15,37])))
theorem ok0babbaaabaaaaaaaaaa : confirms t0babbaaabaaaaaaaaaa g0babbaaabaaaaaaaaaa = true := by decide +kernel
def g0babbaaabaaaaaaaaab : G := neqEdge g0babbaaabaaaaaaaaa 15 31
def t0babbaaabaaaaaaaaab : Tree := (.split 1 10 (.split 1 24 (.split 2 3 (.split 1 23 (.split 2 15 (.split 0 1 (.split 2 32 (.split 5 25 (.split 7 9 (.split 0 4 (.split 7 11 (.leaf ![0,2,5,7,20,33]) (.leaf ![7,11,0,2,5,13])) (.leaf ![0,4,2,5,7,13])) (.leaf ![7,9,0,2,5,31])) (.leaf ![5,25,0,2,9,31])) (.leaf ![2,32,0,5,11,13])) (.leaf ![0,1,2,5,7,13])) (.leaf ![2,15,1,5,7,37])) (.leaf ![1,23,2,5,9,34])) (.leaf ![2,3,1,5,7,13])) (.leaf ![1,24,5,15,17,31])) (.leaf ![1,10,5,7,15,31]))
theorem ok0babbaaabaaaaaaaaab : confirms t0babbaaabaaaaaaaaab g0babbaaabaaaaaaaaab = true := by decide +kernel
def t0babbaaabaaaaaaaaa : Tree := .split 15 31 t0babbaaabaaaaaaaaaa t0babbaaabaaaaaaaaab
theorem ok0babbaaabaaaaaaaaa : confirms t0babbaaabaaaaaaaaa g0babbaaabaaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaaaaa,ok0babbaaabaaaaaaaaab⟩
def g0babbaaabaaaaaaaab : G := neqEdge g0babbaaabaaaaaaaa 15 43
def t0babbaaabaaaaaaaab : Tree := (.split 9 43 (.split 12 23 (.split 1 9 (.split 0 2 (.split 0 26 (.split 0 24 (.leaf ![0,1,5,7,15,37]) (.leaf ![0,24,1,5,15,17])) (.leaf ![0,26,1,4,5,15])) (.leaf ![0,2,1,5,7,13])) (.split 1 4 (.split 1 12 (.split 1 24 (.split 2 3 (.split 2 15 (.split 0 1 (.split 2 32 (.split 7 9 (.leaf ![0,2,5,7,20,33]) (.leaf ![7,9,0,2,5,37])) (.leaf ![2,32,0,5,11,13])) (.leaf ![0,1,2,5,7,13])) (.leaf ![2,15,1,5,7,37])) (.leaf ![2,3,1,5,7,13])) (.leaf ![1,24,5,9,15,37])) (.leaf ![1,12,5,9,15,33])) (.leaf ![1,4,5,9,15,26]))) (.leaf ![12,23,5,9,15,33])) (.leaf ![9,43,5,15,24,37]))
theorem ok0babbaaabaaaaaaaab : confirms t0babbaaabaaaaaaaab g0babbaaabaaaaaaaab = true := by decide +kernel
def t0babbaaabaaaaaaaa : Tree := .split 15 43 t0babbaaabaaaaaaaaa t0babbaaabaaaaaaaab
theorem ok0babbaaabaaaaaaaa : confirms t0babbaaabaaaaaaaa g0babbaaabaaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaaaa,ok0babbaaabaaaaaaaab⟩
def g0babbaaabaaaaaaab : G := neqEdge g0babbaaabaaaaaaa 5 6
def g0babbaaabaaaaaaaba : G := eqEdge g0babbaaabaaaaaaab 15 43
def g0babbaaabaaaaaaabaa : G := eqEdge g0babbaaabaaaaaaaba 15 31
def t0babbaaabaaaaaaabaa : Tree := (.split 3 15 (.split 0 1 (.split 0 10 (.split 0 21 (.split 0 23 (.split 0 24 (.split 2 3 (.split 2 32 (.split 2 35 (.split 6 7 (.split 6 9 (.split 0 4 (.split 0 12 (.split 5 25 (.split 6 11 (.leaf ![0,2,5,6,20,33]) (.leaf ![6,11,0,2,5,13])) (.leaf ![5,25,0,2,6,22])) (.leaf ![0,12,2,5,6,28])) (.leaf ![0,4,2,5,6,13])) (.leaf ![6,9,0,2,5,27])) (.leaf ![6,7,0,2,5,37])) (.leaf ![2,35,0,5,6,22])) (.leaf ![2,32,0,5,11,13])) (.leaf ![2,3,0,5,7,13])) (.leaf ![0,24,3,5,9,37])) (.leaf ![0,23,3,5,9,34])) (.leaf ![0,21,3,5,6,28])) (.leaf ![0,10,3,5,6,30])) (.leaf ![0,1,3,5,7,13])) (.split 1 3 (.split 1 9 (.split 0 2 (.split 0 26 (.split 0 24 (.leaf ![0,1,5,7,15,37]) (.leaf ![0,24,1,5,15,17])) (.leaf ![0,26,1,4,5,15])) (.leaf ![0,2,1,5,7,13])) (.leaf ![1,9,5,15,24,37])) (.leaf ![1,3,5,7,15,37])))
theorem ok0babbaaabaaaaaaabaa : confirms t0babbaaabaaaaaaabaa g0babbaaabaaaaaaabaa = true := by decide +kernel
def g0babbaaabaaaaaaabab : G := neqEdge g0babbaaabaaaaaaaba 15 31
def t0babbaaabaaaaaaabab : Tree := (.split 1 10 (.split 1 21 (.split 1 24 (.split 2 3 (.split 1 23 (.split 2 15 (.split 0 1 (.split 2 32 (.split 2 35 (.split 5 25 (.split 6 7 (.split 6 9 (.split 0 4 (.split 0 12 (.split 6 11 (.leaf ![0,2,5,6,20,33]) (.leaf ![6,11,0,2,5,13])) (.leaf ![0,12,2,5,6,28])) (.leaf ![0,4,2,5,6,13])) (.leaf ![6,9,0,2,5,27])) (.leaf ![6,7,0,2,5,37])) (.leaf ![5,25,0,2,9,31])) (.leaf ![2,35,0,5,6,22])) (.leaf ![2,32,0,5,11,13])) (.leaf ![0,1,2,5,6,28])) (.leaf ![2,15,1,5,7,37])) (.leaf ![1,23,2,5,9,34])) (.leaf ![2,3,1,5,7,13])) (.leaf ![1,24,5,15,17,31])) (.leaf ![1,21,5,6,15,37])) (.leaf ![1,10,5,7,15,31]))
theorem ok0babbaaabaaaaaaabab : confirms t0babbaaabaaaaaaabab g0babbaaabaaaaaaabab = true := by decide +kernel
def t0babbaaabaaaaaaaba : Tree := .split 15 31 t0babbaaabaaaaaaabaa t0babbaaabaaaaaaabab
theorem ok0babbaaabaaaaaaaba : confirms t0babbaaabaaaaaaaba g0babbaaabaaaaaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaabaa,ok0babbaaabaaaaaaabab⟩
def g0babbaaabaaaaaaabb : G := neqEdge g0babbaaabaaaaaaab 15 43
def t0babbaaabaaaaaaabb : Tree := (.split 0 23 (.split 0 12 (.split 0 27 (.split 0 2 (.leaf ![0,1,5,15,22,33]) (.leaf ![0,2,1,5,7,13])) (.leaf ![0,27,5,6,15,43])) (.leaf ![0,12,5,15,33,43])) (.leaf ![0,23,5,6,15,43]))
theorem ok0babbaaabaaaaaaabb : confirms t0babbaaabaaaaaaabb g0babbaaabaaaaaaabb = true := by decide +kernel
def t0babbaaabaaaaaaab : Tree := .split 15 43 t0babbaaabaaaaaaaba t0babbaaabaaaaaaabb
theorem ok0babbaaabaaaaaaab : confirms t0babbaaabaaaaaaab g0babbaaabaaaaaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaaba,ok0babbaaabaaaaaaabb⟩
def t0babbaaabaaaaaaa : Tree := .split 5 6 t0babbaaabaaaaaaaa t0babbaaabaaaaaaab
theorem ok0babbaaabaaaaaaa : confirms t0babbaaabaaaaaaa g0babbaaabaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaaa,ok0babbaaabaaaaaaab⟩
def g0babbaaabaaaaaab : G := neqEdge g0babbaaabaaaaaa 33 36
def t0babbaaabaaaaaab : Tree := (.leaf ![33,36,1,5,15,22])
theorem ok0babbaaabaaaaaab : confirms t0babbaaabaaaaaab g0babbaaabaaaaaab = true := by decide +kernel
def t0babbaaabaaaaaa : Tree := .split 33 36 t0babbaaabaaaaaaa t0babbaaabaaaaaab
theorem ok0babbaaabaaaaaa : confirms t0babbaaabaaaaaa g0babbaaabaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaaa,ok0babbaaabaaaaaab⟩
def g0babbaaabaaaaab : G := neqEdge g0babbaaabaaaaa 15 42
def t0babbaaabaaaaab : Tree := (.leaf ![15,42,1,5,7,37])
theorem ok0babbaaabaaaaab : confirms t0babbaaabaaaaab g0babbaaabaaaaab = true := by decide +kernel
def t0babbaaabaaaaa : Tree := .split 15 42 t0babbaaabaaaaaa t0babbaaabaaaaab
theorem ok0babbaaabaaaaa : confirms t0babbaaabaaaaa g0babbaaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaaa,ok0babbaaabaaaaab⟩
def g0babbaaabaaaab : G := neqEdge g0babbaaabaaaa 37 40
def t0babbaaabaaaab : Tree := (.leaf ![37,40,5,9,15,24])
theorem ok0babbaaabaaaab : confirms t0babbaaabaaaab g0babbaaabaaaab = true := by decide +kernel
def t0babbaaabaaaa : Tree := .split 37 40 t0babbaaabaaaaa t0babbaaabaaaab
theorem ok0babbaaabaaaa : confirms t0babbaaabaaaa g0babbaaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaaa,ok0babbaaabaaaab⟩
def g0babbaaabaaab : G := neqEdge g0babbaaabaaa 9 18
def t0babbaaabaaab : Tree := (.leaf ![9,18,5,15,24,37])
theorem ok0babbaaabaaab : confirms t0babbaaabaaab g0babbaaabaaab = true := by decide +kernel
def t0babbaaabaaa : Tree := .split 9 18 t0babbaaabaaaa t0babbaaabaaab
theorem ok0babbaaabaaa : confirms t0babbaaabaaa g0babbaaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaaa,ok0babbaaabaaab⟩
def g0babbaaabaab : G := neqEdge g0babbaaabaa 5 14
def t0babbaaabaab : Tree := (.split 5 15 (.split 7 35 (.split 2 5 (.split 0 1 (.split 2 32 (.split 7 11 (.leaf ![0,2,7,14,22,33]) (.leaf ![7,11,0,2,13,14])) (.leaf ![2,32,0,11,13,14])) (.leaf ![0,1,2,7,13,14])) (.leaf ![2,5,1,7,14,22])) (.leaf ![7,35,1,5,14,40])) (.leaf ![5,15,1,14,19,30]))
theorem ok0babbaaabaab : confirms t0babbaaabaab g0babbaaabaab = true := by decide +kernel
def t0babbaaabaa : Tree := .split 5 14 t0babbaaabaaa t0babbaaabaab
theorem ok0babbaaabaa : confirms t0babbaaabaa g0babbaaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaaa,ok0babbaaabaab⟩
def g0babbaaabab : G := neqEdge g0babbaaaba 14 41
def t0babbaaabab : Tree := (.split 1 12 (.split 1 44 (.split 2 3 (.split 2 15 (.leaf ![1,2,14,19,34,41]) (.leaf ![2,15,1,7,14,41])) (.leaf ![2,3,1,7,13,14])) (.leaf ![1,44,7,14,15,41])) (.leaf ![1,12,14,15,33,41]))
theorem ok0babbaaabab : confirms t0babbaaabab g0babbaaabab = true := by decide +kernel
def t0babbaaaba : Tree := .split 14 41 t0babbaaabaa t0babbaaabab
theorem ok0babbaaaba : confirms t0babbaaaba g0babbaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaabaa,ok0babbaaabab⟩
def g0babbaaabb : G := neqEdge g0babbaaab 2 29
def t0babbaaabb : Tree := (.leaf ![2,29,1,7,13,14])
theorem ok0babbaaabb : confirms t0babbaaabb g0babbaaabb = true := by decide +kernel
def t0babbaaab : Tree := .split 2 29 t0babbaaaba t0babbaaabb
theorem ok0babbaaab : confirms t0babbaaab g0babbaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaaba,ok0babbaaabb⟩
def t0babbaaa : Tree := .split 7 14 t0babbaaaa t0babbaaab
theorem ok0babbaaa : confirms t0babbaaa g0babbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaaa,ok0babbaaab⟩
def g0babbaab : G := neqEdge g0babbaa 14 38
def g0babbaaba : G := eqEdge g0babbaab 2 32
def g0babbaabaa : G := eqEdge g0babbaaba 2 15
def g0babbaabaaa : G := eqEdge g0babbaabaa 9 20
def g0babbaabaaaa : G := eqEdge g0babbaabaaa 1 9
def g0babbaabaaaaa : G := eqEdge g0babbaabaaaa 2 29
def t0babbaabaaaaa : Tree := (.split 2 31 (.split 4 19 (.split 4 23 (.split 4 38 (.split 1 10 (.split 4 17 (.split 4 12 (.split 4 22 (.split 13 24 (.split 13 28 (.split 6 14 (.split 1 11 (.split 0 2 (.split 1 18 (.split 1 43 (.split 4 7 (.split 0 26 (.split 0 36 (.split 4 37 (.split 5 6 (.split 5 25 (.split 5 40 (.leaf ![0,1,4,5,33,41]) (.leaf ![5,40,0,1,4,13])) (.leaf ![5,25,0,1,4,42])) (.leaf ![5,6,0,1,4,13])) (.leaf ![4,37,0,1,5,13])) (.leaf ![0,36,1,4,6,42])) (.leaf ![0,26,1,4,6,42])) (.leaf ![4,7,0,1,5,13])) (.leaf ![1,43,0,4,6,13])) (.leaf ![1,18,0,6,13,37])) (.leaf ![0,2,1,4,6,13])) (.leaf ![1,11,2,6,13,37])) (.leaf ![6,14,0,4,13,43])) (.leaf ![13,28,1,2,4,14])) (.leaf ![13,24,1,2,4,14])) (.leaf ![4,22,1,2,14,33])) (.leaf ![4,12,1,2,14,28])) (.leaf ![4,17,1,2,14,24])) (.leaf ![1,10,2,4,14,30])) (.leaf ![4,38,1,2,13,14])) (.leaf ![4,23,1,2,14,34])) (.leaf ![4,19,1,2,14,30])) (.leaf ![2,31,1,14,17,24]))
theorem ok0babbaabaaaaa : confirms t0babbaabaaaaa g0babbaabaaaaa = true := by decide +kernel
def g0babbaabaaaab : G := neqEdge g0babbaabaaaa 2 29
def t0babbaabaaaab : Tree := (.leaf ![2,29,1,4,13,14])
theorem ok0babbaabaaaab : confirms t0babbaabaaaab g0babbaabaaaab = true := by decide +kernel
def t0babbaabaaaa : Tree := .split 2 29 t0babbaabaaaaa t0babbaabaaaab
theorem ok0babbaabaaaa : confirms t0babbaabaaaa g0babbaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaabaaaaa,ok0babbaabaaaab⟩
def g0babbaabaaab : G := neqEdge g0babbaabaaa 1 9
def t0babbaabaaab : Tree := (.leaf ![1,9,2,7,40,41])
theorem ok0babbaabaaab : confirms t0babbaabaaab g0babbaabaaab = true := by decide +kernel
def t0babbaabaaa : Tree := .split 1 9 t0babbaabaaaa t0babbaabaaab
theorem ok0babbaabaaa : confirms t0babbaabaaa g0babbaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaabaaaa,ok0babbaabaaab⟩
def g0babbaabaab : G := neqEdge g0babbaabaa 9 20
def t0babbaabaab : Tree := (.leaf ![9,20,2,14,24,38])
theorem ok0babbaabaab : confirms t0babbaabaab g0babbaabaab = true := by decide +kernel
def t0babbaabaa : Tree := .split 9 20 t0babbaabaaa t0babbaabaab
theorem ok0babbaabaa : confirms t0babbaabaa g0babbaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaabaaa,ok0babbaabaab⟩
def g0babbaabab : G := neqEdge g0babbaaba 2 15
def t0babbaabab : Tree := (.leaf ![2,15,1,7,40,41])
theorem ok0babbaabab : confirms t0babbaabab g0babbaabab = true := by decide +kernel
def t0babbaaba : Tree := .split 2 15 t0babbaabaa t0babbaabab
theorem ok0babbaaba : confirms t0babbaaba g0babbaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaabaa,ok0babbaabab⟩
def g0babbaabb : G := neqEdge g0babbaab 2 32
def t0babbaabb : Tree := (.leaf ![2,32,1,13,14,38])
theorem ok0babbaabb : confirms t0babbaabb g0babbaabb = true := by decide +kernel
def t0babbaab : Tree := .split 2 32 t0babbaaba t0babbaabb
theorem ok0babbaab : confirms t0babbaab g0babbaab = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaba,ok0babbaabb⟩
def t0babbaa : Tree := .split 14 38 t0babbaaa t0babbaab
theorem ok0babbaa : confirms t0babbaa g0babbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaaa,ok0babbaab⟩
def g0babbab : G := neqEdge g0babba 14 39
def t0babbab : Tree := (.leaf ![14,39,1,15,19,30])
theorem ok0babbab : confirms t0babbab g0babbab = true := by decide +kernel
def t0babba : Tree := .split 14 39 t0babbaa t0babbab
theorem ok0babba : confirms t0babba g0babba = true := Bool.and_eq_true_iff.mpr ⟨ok0babbaa,ok0babbab⟩
def g0babbb : G := neqEdge g0babb 15 16
def t0babbb : Tree := (.split 1 16 (.split 4 10 (.split 4 19 (.split 4 44 (.split 11 12 (.split 11 20 (.split 4 11 (.split 1 9 (.split 4 17 (.split 4 22 (.split 7 33 (.split 0 1 (.split 0 3 (.split 2 4 (.split 5 6 (.split 5 24 (.leaf ![0,2,5,7,31,39]) (.leaf ![5,24,0,2,37,43])) (.leaf ![5,6,0,2,35,37])) (.leaf ![2,4,0,7,13,14])) (.leaf ![0,3,4,7,13,14])) (.leaf ![0,1,4,7,13,14])) (.leaf ![7,33,1,4,15,41])) (.leaf ![4,22,1,14,15,33])) (.leaf ![4,17,1,24,31,39])) (.leaf ![1,9,4,24,31,39])) (.leaf ![4,11,1,7,15,41])) (.leaf ![11,20,1,14,15,33])) (.leaf ![11,12,1,14,15,33])) (.leaf ![4,44,1,7,15,41])) (.leaf ![4,19,1,14,15,30])) (.leaf ![4,10,1,14,15,30])) (.leaf ![1,16,14,15,19,30]))
theorem ok0babbb : confirms t0babbb g0babbb = true := by decide +kernel
def t0babb : Tree := .split 15 16 t0babba t0babbb
theorem ok0babb : confirms t0babb g0babb = true := Bool.and_eq_true_iff.mpr ⟨ok0babba,ok0babbb⟩
def t0bab : Tree := .split 14 16 t0baba t0babb
theorem ok0bab : confirms t0bab g0bab = true := Bool.and_eq_true_iff.mpr ⟨ok0baba,ok0babb⟩
def t0ba : Tree := .split 14 15 t0baa t0bab
theorem ok0ba : confirms t0ba g0ba = true := Bool.and_eq_true_iff.mpr ⟨ok0baa,ok0bab⟩
def g0bb : G := neqEdge g0b 1 8
def g0bba : G := eqEdge g0bb 1 39
def g0bbaa : G := eqEdge g0bba 14 16
def g0bbaaa : G := eqEdge g0bbaa 13 24
def g0bbaaaa : G := eqEdge g0bbaaa 14 15
def t0bbaaaa : Tree := (.split 1 2 (.split 1 40 (.split 3 9 (.split 7 38 (.split 13 41 (.split 13 22 (.split 13 30 (.split 14 26 (.split 0 1 (.leaf ![0,3,7,13,14,42]) (.leaf ![0,1,7,13,14,43])) (.leaf ![14,26,1,8,13,17])) (.leaf ![13,30,1,8,14,19])) (.leaf ![13,22,1,8,14,33])) (.leaf ![13,41,1,3,7,14])) (.leaf ![7,38,1,3,13,14])) (.leaf ![3,9,1,13,14,38])) (.leaf ![1,40,3,7,13,14])) (.leaf ![1,2,9,13,14,38]))
theorem ok0bbaaaa : confirms t0bbaaaa g0bbaaaa = true := by decide +kernel
def g0bbaaab : G := neqEdge g0bbaaa 14 15
def g0bbaaaba : G := eqEdge g0bbaaab 9 14
def g0bbaaabaa : G := eqEdge g0bbaaaba 7 9
def g0bbaaabaaa : G := eqEdge g0bbaaabaa 7 8
def g0bbaaabaaaa : G := eqEdge g0bbaaabaaa 3 32
def g0bbaaabaaaaa : G := eqEdge g0bbaaabaaaa 7 43
def g0bbaaabaaaaaa : G := eqEdge g0bbaaabaaaaa 3 15
def t0bbaaabaaaaaa : Tree := (.split 1 20 (.split 1 41 (.split 2 3 (.split 2 31 (.split 2 35 (.split 1 5 (.split 0 2 (.split 1 6 (.split 0 36 (.split 1 11 (.split 1 18 (.split 1 25 (.split 10 13 (.split 1 4 (.split 10 19 (.split 10 21 (.leaf ![0,1,7,10,17,28]) (.leaf ![10,21,0,1,7,40])) (.leaf ![10,19,0,1,7,30])) (.leaf ![1,4,0,7,10,30])) (.leaf ![10,13,0,1,7,38])) (.leaf ![1,25,0,7,21,42])) (.leaf ![1,18,0,7,13,37])) (.leaf ![1,11,0,7,13,37])) (.leaf ![0,36,1,7,21,42])) (.leaf ![1,6,0,7,37,42])) (.leaf ![0,2,1,7,13,38])) (.leaf ![1,5,2,7,12,28])) (.leaf ![2,35,1,7,38,44])) (.leaf ![2,31,1,7,13,17])) (.leaf ![2,3,1,7,13,38])) (.leaf ![1,41,3,7,19,34])) (.leaf ![1,20,3,7,13,38]))
theorem ok0bbaaabaaaaaa : confirms t0bbaaabaaaaaa g0bbaaabaaaaaa = true := by decide +kernel
def g0bbaaabaaaaab : G := neqEdge g0bbaaabaaaaa 3 15
def g0bbaaabaaaaaba : G := eqEdge g0bbaaabaaaaab 1 15
def t0bbaaabaaaaaba : Tree := (.split 1 37 (.split 3 5 (.leaf ![1,3,7,35,38,44]) (.leaf ![3,5,1,7,12,28])) (.leaf ![1,37,3,7,11,13]))
theorem ok0bbaaabaaaaaba : confirms t0bbaaabaaaaaba g0bbaaabaaaaaba = true := by decide +kernel
def g0bbaaabaaaaabb : G := neqEdge g0bbaaabaaaaab 1 15
def g0bbaaabaaaaabba : G := eqEdge g0bbaaabaaaaabb 3 30
def g0bbaaabaaaaabbaa : G := eqEdge g0bbaaabaaaaabba 15 34
def g0bbaaabaaaaabbaaa : G := eqEdge g0bbaaabaaaaabbaa 13 15
def t0bbaaabaaaaabbaaa : Tree := (.split 1 10 (.split 1 21 (.split 2 3 (.split 1 41 (.split 1 5 (.split 0 2 (.leaf ![0,1,6,7,37,42]) (.leaf ![0,2,1,6,7,28])) (.leaf ![1,5,2,7,12,28])) (.leaf ![1,41,2,7,13,19])) (.leaf ![2,3,1,7,13,38])) (.leaf ![1,21,3,6,7,28])) (.leaf ![1,10,3,7,13,38]))
theorem ok0bbaaabaaaaabbaaa : confirms t0bbaaabaaaaabbaaa g0bbaaabaaaaabbaaa = true := by decide +kernel
def g0bbaaabaaaaabbaab : G := neqEdge g0bbaaabaaaaabbaa 13 15
def t0bbaaabaaaaabbaab : Tree := (.split 0 3 (.split 0 17 (.split 1 4 (.split 1 11 (.split 1 18 (.split 6 25 (.split 13 19 (.split 1 5 (.split 0 33 (.split 0 2 (.split 1 20 (.split 1 41 (.split 1 6 (.split 0 36 (.split 10 12 (.split 10 13 (.split 10 21 (.leaf ![0,1,7,10,37,42]) (.leaf ![10,21,0,1,7,15])) (.leaf ![10,13,0,1,7,15])) (.leaf ![10,12,0,1,7,15])) (.leaf ![0,36,1,7,21,42])) (.leaf ![1,6,0,7,37,42])) (.leaf ![1,41,0,7,12,15])) (.leaf ![1,20,0,7,13,15])) (.leaf ![0,2,7,13,15,41])) (.leaf ![0,33,1,7,12,15])) (.leaf ![1,5,0,7,13,37])) (.leaf ![13,19,0,1,7,15])) (.leaf ![6,25,0,7,21,42])) (.leaf ![1,18,0,7,13,15])) (.leaf ![1,11,0,7,13,15])) (.leaf ![1,4,0,7,13,15])) (.leaf ![0,17,1,7,13,15])) (.leaf ![0,3,7,11,13,15]))
theorem ok0bbaaabaaaaabbaab : confirms t0bbaaabaaaaabbaab g0bbaaabaaaaabbaab = true := by decide +kernel
def t0bbaaabaaaaabbaa : Tree := .split 13 15 t0bbaaabaaaaabbaaa t0bbaaabaaaaabbaab
theorem ok0bbaaabaaaaabbaa : confirms t0bbaaabaaaaabbaa g0bbaaabaaaaabbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaabbaaa,ok0bbaaabaaaaabbaab⟩
def g0bbaaabaaaaabbab : G := neqEdge g0bbaaabaaaaabba 15 34
def t0bbaaabaaaaabbab : Tree := (.leaf ![15,34,1,3,7,19])
theorem ok0bbaaabaaaaabbab : confirms t0bbaaabaaaaabbab g0bbaaabaaaaabbab = true := by decide +kernel
def t0bbaaabaaaaabba : Tree := .split 15 34 t0bbaaabaaaaabbaa t0bbaaabaaaaabbab
theorem ok0bbaaabaaaaabba : confirms t0bbaaabaaaaabba g0bbaaabaaaaabba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaabbaa,ok0bbaaabaaaaabbab⟩
def g0bbaaabaaaaabbb : G := neqEdge g0bbaaabaaaaabb 3 30
def t0bbaaabaaaaabbb : Tree := (.leaf ![3,30,1,7,15,19])
theorem ok0bbaaabaaaaabbb : confirms t0bbaaabaaaaabbb g0bbaaabaaaaabbb = true := by decide +kernel
def t0bbaaabaaaaabb : Tree := .split 3 30 t0bbaaabaaaaabba t0bbaaabaaaaabbb
theorem ok0bbaaabaaaaabb : confirms t0bbaaabaaaaabb g0bbaaabaaaaabb = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaabba,ok0bbaaabaaaaabbb⟩
def t0bbaaabaaaaab : Tree := .split 1 15 t0bbaaabaaaaaba t0bbaaabaaaaabb
theorem ok0bbaaabaaaaab : confirms t0bbaaabaaaaab g0bbaaabaaaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaaba,ok0bbaaabaaaaabb⟩
def t0bbaaabaaaaa : Tree := .split 3 15 t0bbaaabaaaaaa t0bbaaabaaaaab
theorem ok0bbaaabaaaaa : confirms t0bbaaabaaaaa g0bbaaabaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaaa,ok0bbaaabaaaaab⟩
def g0bbaaabaaaab : G := neqEdge g0bbaaabaaaa 7 43
def t0bbaaabaaaab : Tree := (.split 0 1 (.split 0 37 (.split 3 31 (.split 3 43 (.split 11 17 (.split 11 38 (.split 13 26 (.split 13 27 (.split 13 28 (.split 6 7 (.split 13 15 (.leaf ![0,5,6,13,19,30]) (.split 11 41 (.leaf ![0,3,6,11,19,34]) (.leaf ![11,41,6,13,15,44]))) (.split 0 21 (.split 0 20 (.split 2 3 (.split 0 41 (.split 2 5 (.leaf ![0,2,7,11,13,44]) (.leaf ![2,5,0,7,12,13])) (.leaf ![0,41,2,7,13,40])) (.leaf ![2,3,0,7,11,13])) (.leaf ![0,20,7,11,15,33])) (.leaf ![0,21,3,6,7,13]))) (.leaf ![13,28,0,3,7,11])) (.leaf ![13,27,0,3,7,11])) (.leaf ![13,26,0,3,7,11])) (.leaf ![11,38,0,3,7,13])) (.leaf ![11,17,0,3,7,13])) (.leaf ![3,43,0,7,13,38])) (.leaf ![3,31,0,7,11,13])) (.leaf ![0,37,3,7,11,13])) (.leaf ![0,1,7,13,38,43]))
theorem ok0bbaaabaaaab : confirms t0bbaaabaaaab g0bbaaabaaaab = true := by decide +kernel
def t0bbaaabaaaa : Tree := .split 7 43 t0bbaaabaaaaa t0bbaaabaaaab
theorem ok0bbaaabaaaa : confirms t0bbaaabaaaa g0bbaaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaaa,ok0bbaaabaaaab⟩
def g0bbaaabaaab : G := neqEdge g0bbaaabaaa 3 32
def t0bbaaabaaab : Tree := (.leaf ![3,32,1,7,13,38])
theorem ok0bbaaabaaab : confirms t0bbaaabaaab g0bbaaabaaab = true := by decide +kernel
def t0bbaaabaaa : Tree := .split 3 32 t0bbaaabaaaa t0bbaaabaaab
theorem ok0bbaaabaaa : confirms t0bbaaabaaa g0bbaaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaaa,ok0bbaaabaaab⟩
def g0bbaaabaab : G := neqEdge g0bbaaabaa 7 8
def t0bbaaabaab : Tree := (.split 1 5 (.split 0 3 (.split 1 11 (.leaf ![1,7,8,15,19,30]) (.leaf ![1,11,0,7,13,37])) (.leaf ![0,3,1,7,13,38])) (.leaf ![1,5,7,8,19,30]))
theorem ok0bbaaabaab : confirms t0bbaaabaab g0bbaaabaab = true := by decide +kernel
def t0bbaaabaa : Tree := .split 7 8 t0bbaaabaaa t0bbaaabaab
theorem ok0bbaaabaa : confirms t0bbaaabaa g0bbaaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaaa,ok0bbaaabaab⟩
def g0bbaaabab : G := neqEdge g0bbaaaba 7 9
def t0bbaaabab : Tree := (.split 1 40 (.split 3 29 (.split 3 31 (.split 7 17 (.split 1 42 (.split 0 3 (.split 1 5 (.split 1 11 (.leaf ![1,7,9,15,41,44]) (.leaf ![1,11,0,9,13,37])) (.leaf ![1,5,0,7,8,28])) (.leaf ![0,3,1,7,9,13])) (.leaf ![1,42,7,8,26,41])) (.leaf ![7,17,1,3,9,13])) (.leaf ![3,31,1,7,9,13])) (.leaf ![3,29,1,7,9,13])) (.leaf ![1,40,3,7,9,13]))
theorem ok0bbaaabab : confirms t0bbaaabab g0bbaaabab = true := by decide +kernel
def t0bbaaaba : Tree := .split 7 9 t0bbaaabaa t0bbaaabab
theorem ok0bbaaaba : confirms t0bbaaaba g0bbaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabaa,ok0bbaaabab⟩
def g0bbaaabb : G := neqEdge g0bbaaab 9 14
def g0bbaaabba : G := eqEdge g0bbaaabb 1 2
def g0bbaaabbaa : G := eqEdge g0bbaaabba 3 9
def g0bbaaabbaaa : G := eqEdge g0bbaaabbaa 29 31
def t0bbaaabbaaa : Tree := (.split 1 15 (.split 3 20 (.split 4 7 (.split 1 40 (.split 4 38 (.split 14 29 (.split 14 41 (.split 30 34 (.split 3 10 (.split 4 23 (.split 13 30 (.split 13 26 (.split 0 3 (.split 0 44 (.split 1 6 (.leaf ![0,1,4,13,14,42]) (.leaf ![1,6,0,4,13,43])) (.leaf ![0,44,1,4,13,14])) (.leaf ![0,3,4,6,13,42])) (.leaf ![13,26,1,8,14,17])) (.leaf ![13,30,1,3,4,14])) (.leaf ![4,23,1,3,14,30])) (.leaf ![3,10,1,4,14,30])) (.leaf ![30,34,1,8,14,19])) (.leaf ![14,41,1,3,12,33])) (.leaf ![14,29,1,3,4,13])) (.leaf ![4,38,1,3,13,14])) (.leaf ![1,40,3,4,13,14])) (.leaf ![4,7,1,3,13,29])) (.leaf ![3,20,1,13,14,38])) (.split 8 14 (.split 1 4 (.split 1 12 (.split 3 17 (.split 1 42 (.split 0 3 (.split 0 19 (.leaf ![0,1,8,13,32,37]) (.leaf ![0,19,1,8,15,41])) (.leaf ![0,3,1,5,8,28])) (.leaf ![1,42,3,8,26,41])) (.leaf ![3,17,1,8,13,29])) (.leaf ![1,12,3,8,15,41])) (.leaf ![1,4,3,8,13,29])) (.leaf ![8,14,1,15,19,30])))
theorem ok0bbaaabbaaa : confirms t0bbaaabbaaa g0bbaaabbaaa = true := by decide +kernel
def g0bbaaabbaab : G := neqEdge g0bbaaabbaa 29 31
def t0bbaaabbaab : Tree := (.leaf ![29,31,1,3,7,13])
theorem ok0bbaaabbaab : confirms t0bbaaabbaab g0bbaaabbaab = true := by decide +kernel
def t0bbaaabbaa : Tree := .split 29 31 t0bbaaabbaaa t0bbaaabbaab
theorem ok0bbaaabbaa : confirms t0bbaaabbaa g0bbaaabbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabbaaa,ok0bbaaabbaab⟩
def g0bbaaabbab : G := neqEdge g0bbaaabba 3 9
def t0bbaaabbab : Tree := (.leaf ![3,9,1,13,14,38])
theorem ok0bbaaabbab : confirms t0bbaaabbab g0bbaaabbab = true := by decide +kernel
def t0bbaaabba : Tree := .split 3 9 t0bbaaabbaa t0bbaaabbab
theorem ok0bbaaabba : confirms t0bbaaabba g0bbaaabba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabbaa,ok0bbaaabbab⟩
def g0bbaaabbb : G := neqEdge g0bbaaabb 1 2
def t0bbaaabbb : Tree := (.leaf ![1,2,9,13,14,38])
theorem ok0bbaaabbb : confirms t0bbaaabbb g0bbaaabbb = true := by decide +kernel
def t0bbaaabb : Tree := .split 1 2 t0bbaaabba t0bbaaabbb
theorem ok0bbaaabb : confirms t0bbaaabb g0bbaaabb = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaabba,ok0bbaaabbb⟩
def t0bbaaab : Tree := .split 9 14 t0bbaaaba t0bbaaabb
theorem ok0bbaaab : confirms t0bbaaab g0bbaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaaba,ok0bbaaabb⟩
def t0bbaaa : Tree := .split 14 15 t0bbaaaa t0bbaaab
theorem ok0bbaaa : confirms t0bbaaa g0bbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaaa,ok0bbaaab⟩
def g0bbaab : G := neqEdge g0bbaa 13 24
def t0bbaab : Tree := (.leaf ![13,24,1,3,14,38])
theorem ok0bbaab : confirms t0bbaab g0bbaab = true := by decide +kernel
def t0bbaa : Tree := .split 13 24 t0bbaaa t0bbaab
theorem ok0bbaa : confirms t0bbaa g0bbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaaa,ok0bbaab⟩
def g0bbab : G := neqEdge g0bba 14 16
def g0bbaba : G := eqEdge g0bbab 15 16
def g0bbabaa : G := eqEdge g0bbaba 8 14
def g0bbabaaa : G := eqEdge g0bbabaa 7 8
def g0bbabaaaa : G := eqEdge g0bbabaaa 7 9
def t0bbabaaaa : Tree := (.split 1 20 (.split 3 15 (.split 1 41 (.split 2 3 (.split 2 31 (.split 2 32 (.split 2 35 (.split 1 5 (.split 0 2 (.split 1 18 (.split 7 43 (.split 1 6 (.split 0 36 (.split 1 25 (.split 10 13 (.split 1 4 (.split 10 19 (.split 10 23 (.split 10 24 (.split 1 11 (.split 10 21 (.leaf ![0,1,7,10,17,28]) (.leaf ![10,21,0,1,7,40])) (.leaf ![1,11,0,7,10,37])) (.leaf ![10,24,0,1,7,38])) (.leaf ![10,23,0,1,7,34])) (.leaf ![10,19,0,1,7,30])) (.leaf ![1,4,0,7,10,30])) (.leaf ![10,13,0,1,7,38])) (.leaf ![1,25,0,7,21,42])) (.leaf ![0,36,1,7,21,42])) (.leaf ![1,6,0,7,37,42])) (.leaf ![7,43,0,1,24,37])) (.leaf ![1,18,0,7,24,37])) (.leaf ![0,2,1,7,13,38])) (.leaf ![1,5,2,7,12,28])) (.leaf ![2,35,1,7,38,44])) (.leaf ![2,32,1,7,13,38])) (.leaf ![2,31,1,7,17,24])) (.leaf ![2,3,1,7,13,38])) (.leaf ![1,41,3,7,19,34])) (.leaf ![3,15,1,7,24,38])) (.leaf ![1,20,7,15,24,38]))
theorem ok0bbabaaaa : confirms t0bbabaaaa g0bbabaaaa = true := by decide +kernel
def g0bbabaaab : G := neqEdge g0bbabaaa 7 9
def g0bbabaaaba : G := eqEdge g0bbabaaab 9 33
def g0bbabaaabaa : G := eqEdge g0bbabaaaba 1 20
def g0bbabaaabaaa : G := eqEdge g0bbabaaabaa 12 40
def g0bbabaaabaaaa : G := eqEdge g0bbabaaabaaa 15 29
def g0bbabaaabaaaaa : G := eqEdge g0bbabaaabaaaa 7 38
def t0bbabaaabaaaaa : Tree := (.split 1 12 (.split 5 15 (.split 5 31 (.split 5 34 (.split 1 2 (.split 1 4 (.split 3 9 (.split 0 3 (.split 0 17 (.split 0 19 (.split 0 21 (.split 0 35 (.split 1 11 (.split 1 18 (.split 1 23 (.split 1 42 (.split 1 44 (.split 5 26 (.leaf ![0,1,5,7,24,43]) (.leaf ![5,26,0,1,7,41])) (.leaf ![1,44,0,5,7,41])) (.leaf ![1,42,0,7,26,41])) (.leaf ![1,23,0,7,36,43])) (.leaf ![1,18,0,5,7,24])) (.leaf ![1,11,0,5,7,13])) (.leaf ![0,35,1,5,7,22])) (.leaf ![0,21,1,5,7,28])) (.leaf ![0,19,1,5,7,41])) (.leaf ![0,17,1,5,7,24])) (.leaf ![0,3,5,7,11,13])) (.leaf ![3,9,1,5,7,24])) (.leaf ![1,4,3,5,7,13])) (.leaf ![1,2,5,7,9,41])) (.leaf ![5,34,1,7,19,41])) (.leaf ![5,31,1,7,9,24])) (.leaf ![5,15,1,7,19,30])) (.leaf ![1,12,7,9,15,24]))
theorem ok0bbabaaabaaaaa : confirms t0bbabaaabaaaaa g0bbabaaabaaaaa = true := by decide +kernel
def g0bbabaaabaaaab : G := neqEdge g0bbabaaabaaaa 7 38
def t0bbabaaabaaaab : Tree := (.split 3 15 (.split 1 41 (.split 1 21 (.split 2 3 (.split 2 32 (.split 2 35 (.split 1 5 (.split 0 2 (.split 6 9 (.leaf ![0,1,6,7,12,28]) (.leaf ![6,9,0,1,37,42])) (.leaf ![0,2,1,7,13,38])) (.leaf ![1,5,2,7,9,12])) (.leaf ![2,35,1,7,38,44])) (.leaf ![2,32,1,7,13,38])) (.leaf ![2,3,1,7,9,38])) (.leaf ![1,21,3,7,12,28])) (.leaf ![1,41,3,7,19,34])) (.leaf ![3,15,1,7,13,38]))
theorem ok0bbabaaabaaaab : confirms t0bbabaaabaaaab g0bbabaaabaaaab = true := by decide +kernel
def t0bbabaaabaaaa : Tree := .split 7 38 t0bbabaaabaaaaa t0bbabaaabaaaab
theorem ok0bbabaaabaaaa : confirms t0bbabaaabaaaa g0bbabaaabaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaabaaaaa,ok0bbabaaabaaaab⟩
def g0bbabaaabaaab : G := neqEdge g0bbabaaabaaa 15 29
def t0bbabaaabaaab : Tree := (.leaf ![15,29,1,7,9,22])
theorem ok0bbabaaabaaab : confirms t0bbabaaabaaab g0bbabaaabaaab = true := by decide +kernel
def t0bbabaaabaaa : Tree := .split 15 29 t0bbabaaabaaaa t0bbabaaabaaab
theorem ok0bbabaaabaaa : confirms t0bbabaaabaaa g0bbabaaabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaabaaaa,ok0bbabaaabaaab⟩
def g0bbabaaabaab : G := neqEdge g0bbabaaabaa 12 40
def t0bbabaaabaab : Tree := (.leaf ![12,40,7,9,15,41])
theorem ok0bbabaaabaab : confirms t0bbabaaabaab g0bbabaaabaab = true := by decide +kernel
def t0bbabaaabaa : Tree := .split 12 40 t0bbabaaabaaa t0bbabaaabaab
theorem ok0bbabaaabaa : confirms t0bbabaaabaa g0bbabaaabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaabaaa,ok0bbabaaabaab⟩
def g0bbabaaabab : G := neqEdge g0bbabaaaba 1 20
def t0bbabaaabab : Tree := (.leaf ![1,20,9,15,24,38])
theorem ok0bbabaaabab : confirms t0bbabaaabab g0bbabaaabab = true := by decide +kernel
def t0bbabaaaba : Tree := .split 1 20 t0bbabaaabaa t0bbabaaabab
theorem ok0bbabaaaba : confirms t0bbabaaaba g0bbabaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaabaa,ok0bbabaaabab⟩
def g0bbabaaabb : G := neqEdge g0bbabaaab 9 33
def t0bbabaaabb : Tree := (.leaf ![9,33,7,12,15,41])
theorem ok0bbabaaabb : confirms t0bbabaaabb g0bbabaaabb = true := by decide +kernel
def t0bbabaaab : Tree := .split 9 33 t0bbabaaaba t0bbabaaabb
theorem ok0bbabaaab : confirms t0bbabaaab g0bbabaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaaba,ok0bbabaaabb⟩
def t0bbabaaa : Tree := .split 7 9 t0bbabaaaa t0bbabaaab
theorem ok0bbabaaa : confirms t0bbabaaa g0bbabaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaaa,ok0bbabaaab⟩
def g0bbabaab : G := neqEdge g0bbabaa 7 8
def t0bbabaab : Tree := (.split 3 29 (.split 3 15 (.split 1 41 (.split 2 3 (.split 12 17 (.split 2 31 (.split 12 22 (.split 12 38 (.split 1 5 (.split 0 2 (.split 0 26 (.split 0 32 (.split 0 35 (.split 1 20 (.split 7 12 (.leaf ![0,1,7,9,24,40]) (.leaf ![7,12,0,1,8,13])) (.leaf ![1,20,0,8,12,33])) (.leaf ![0,35,1,8,12,44])) (.leaf ![0,32,1,8,12,13])) (.leaf ![0,26,1,8,12,44])) (.leaf ![0,2,1,7,8,13])) (.leaf ![1,5,8,12,35,44])) (.leaf ![12,38,1,2,9,24])) (.leaf ![12,22,1,2,8,33])) (.leaf ![2,31,1,9,12,24])) (.leaf ![12,17,1,2,8,28])) (.leaf ![2,3,1,7,8,13])) (.leaf ![1,41,3,8,19,34])) (.leaf ![3,15,1,9,24,38])) (.leaf ![3,29,1,7,8,13]))
theorem ok0bbabaab : confirms t0bbabaab g0bbabaab = true := by decide +kernel
def t0bbabaa : Tree := .split 7 8 t0bbabaaa t0bbabaab
theorem ok0bbabaa : confirms t0bbabaa g0bbabaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaaa,ok0bbabaab⟩
def g0bbabab : G := neqEdge g0bbaba 8 14
def t0bbabab : Tree := (.leaf ![8,14,1,15,19,30])
theorem ok0bbabab : confirms t0bbabab g0bbabab = true := by decide +kernel
def t0bbaba : Tree := .split 8 14 t0bbabaa t0bbabab
theorem ok0bbaba : confirms t0bbaba g0bbaba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabaa,ok0bbabab⟩
def g0bbabb : G := neqEdge g0bbab 15 16
def g0bbabba : G := eqEdge g0bbabb 14 15
def g0bbabbaa : G := eqEdge g0bbabba 8 16
def g0bbabbaaa : G := eqEdge g0bbabbaa 8 9
def g0bbabbaaaa : G := eqEdge g0bbabbaaa 7 8
def t0bbabbaaaa : Tree := (.split 1 4 (.split 3 32 (.split 0 3 (.split 0 30 (.split 1 11 (.split 1 18 (.split 7 43 (.split 6 25 (.split 13 19 (.split 13 24 (.split 0 17 (.split 1 5 (.split 0 33 (.split 0 2 (.split 1 20 (.split 1 41 (.split 1 6 (.split 0 36 (.split 10 12 (.split 10 13 (.split 10 21 (.leaf ![0,1,7,10,37,42]) (.leaf ![10,21,0,1,7,14])) (.leaf ![10,13,0,1,7,14])) (.leaf ![10,12,0,1,7,14])) (.leaf ![0,36,1,7,21,42])) (.leaf ![1,6,0,7,37,42])) (.leaf ![1,41,0,7,12,14])) (.leaf ![1,20,0,7,13,14])) (.leaf ![0,2,7,13,14,41])) (.leaf ![0,33,1,7,12,14])) (.leaf ![1,5,0,7,13,37])) (.leaf ![0,17,1,7,13,14])) (.leaf ![13,24,0,1,7,38])) (.leaf ![13,19,0,1,7,14])) (.leaf ![6,25,0,7,21,42])) (.leaf ![7,43,0,1,24,37])) (.leaf ![1,18,0,7,24,37])) (.leaf ![1,11,0,7,13,14])) (.leaf ![0,30,1,7,14,19])) (.leaf ![0,3,7,11,13,14])) (.leaf ![3,32,1,7,13,38])) (.leaf ![1,4,3,7,13,14]))
theorem ok0bbabbaaaa : confirms t0bbabbaaaa g0bbabbaaaa = true := by decide +kernel
def g0bbabbaaab : G := neqEdge g0bbabbaaa 7 8
def g0bbabbaaaba : G := eqEdge g0bbabbaaab 2 44
def g0bbabbaaabaa : G := eqEdge g0bbabbaaaba 3 8
def t0bbabbaaabaa : Tree := (.split 1 2 (.split 1 12 (.split 5 14 (.split 5 29 (.split 5 34 (.split 7 19 (.split 1 10 (.split 5 32 (.split 1 40 (.split 7 33 (.split 0 3 (.split 1 11 (.split 5 6 (.split 1 42 (.split 5 24 (.split 7 17 (.split 5 26 (.split 7 21 (.split 5 25 (.split 5 36 (.split 7 35 (.leaf ![0,1,5,7,13,38]) (.leaf ![7,35,0,1,5,22])) (.leaf ![5,36,0,1,7,22])) (.leaf ![5,25,0,1,7,22])) (.leaf ![7,21,0,1,5,28])) (.leaf ![5,26,0,1,7,41])) (.leaf ![7,17,0,1,5,31])) (.leaf ![5,24,0,1,37,43])) (.leaf ![1,42,0,5,7,41])) (.leaf ![5,6,0,1,21,28])) (.leaf ![1,11,0,5,7,13])) (.leaf ![0,3,5,7,11,13])) (.leaf ![7,33,1,3,5,41])) (.leaf ![1,40,3,5,7,41])) (.leaf ![5,32,1,3,7,13])) (.leaf ![1,10,3,5,7,30])) (.leaf ![7,19,1,3,5,41])) (.leaf ![5,34,1,3,19,41])) (.leaf ![5,29,1,3,7,13])) (.leaf ![5,14,1,3,19,30])) (.leaf ![1,12,3,14,33,41])) (.leaf ![1,2,3,7,13,14]))
theorem ok0bbabbaaabaa : confirms t0bbabbaaabaa g0bbabbaaabaa = true := by decide +kernel
def g0bbabbaaabab : G := neqEdge g0bbabbaaaba 3 8
def g0bbabbaaababa : G := eqEdge g0bbabbaaabab 8 13
def g0bbabbaaababaa : G := eqEdge g0bbabbaaababa 8 43
def g0bbabbaaababaaa : G := eqEdge g0bbabbaaababaa 14 34
def t0bbabbaaababaaa : Tree := (.split 14 28 (.split 0 2 (.split 1 5 (.split 0 3 (.split 0 33 (.split 1 6 (.split 0 10 (.leaf ![0,1,8,21,36,42]) (.leaf ![0,10,1,7,8,14])) (.leaf ![1,6,0,8,14,22])) (.leaf ![0,33,1,8,12,14])) (.leaf ![0,3,1,7,8,14])) (.leaf ![1,5,8,14,19,30])) (.leaf ![0,2,5,7,8,14])) (.split 1 12 (.split 1 2 (.split 3 17 (.split 3 21 (.split 3 41 (.split 3 22 (.split 3 30 (.split 1 10 (.split 1 37 (.split 3 11 (.leaf ![1,3,6,8,27,42]) (.leaf ![3,11,1,8,14,33])) (.leaf ![1,37,3,5,8,35])) (.leaf ![1,10,3,7,8,14])) (.leaf ![3,30,1,8,14,19])) (.leaf ![3,22,1,8,14,33])) (.leaf ![3,41,1,7,8,14])) (.leaf ![3,21,1,8,14,28])) (.leaf ![3,17,1,8,14,28])) (.leaf ![1,2,7,8,14,41])) (.leaf ![1,12,3,8,14,28])))
theorem ok0bbabbaaababaaa : confirms t0bbabbaaababaaa g0bbabbaaababaaa = true := by decide +kernel
def g0bbabbaaababaab : G := neqEdge g0bbabbaaababaa 14 34
def t0bbabbaaababaab : Tree := (.split 1 23 (.split 1 41 (.split 2 3 (.split 1 5 (.split 0 2 (.leaf ![0,1,6,8,35,37]) (.leaf ![0,2,1,7,8,14])) (.leaf ![1,5,2,8,12,28])) (.leaf ![2,3,1,7,8,14])) (.leaf ![1,41,8,14,19,34])) (.leaf ![1,23,3,8,14,34]))
theorem ok0bbabbaaababaab : confirms t0bbabbaaababaab g0bbabbaaababaab = true := by decide +kernel
def t0bbabbaaababaa : Tree := .split 14 34 t0bbabbaaababaaa t0bbabbaaababaab
theorem ok0bbabbaaababaa : confirms t0bbabbaaababaa g0bbabbaaababaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaababaaa,ok0bbabbaaababaab⟩
def g0bbabbaaababab : G := neqEdge g0bbabbaaababa 8 43
def t0bbabbaaababab : Tree := (.split 3 43 (.split 0 1 (.split 5 14 (.split 0 12 (.split 0 2 (.split 3 11 (.split 3 17 (.split 3 18 (.split 3 21 (.split 3 22 (.split 0 37 (.split 3 41 (.split 3 30 (.split 0 10 (.split 5 29 (.split 5 31 (.split 0 23 (.split 5 32 (.leaf ![0,3,5,8,24,38]) (.leaf ![5,32,0,3,8,19])) (.leaf ![0,23,3,5,8,25])) (.leaf ![5,31,0,3,7,8])) (.leaf ![5,29,0,3,7,8])) (.leaf ![0,10,3,5,7,8])) (.leaf ![3,30,0,5,8,19])) (.leaf ![3,41,0,5,7,8])) (.leaf ![0,37,3,5,8,35])) (.leaf ![3,22,0,5,8,33])) (.leaf ![3,21,0,5,8,28])) (.leaf ![3,18,0,5,8,27])) (.leaf ![3,17,0,5,8,28])) (.leaf ![3,11,0,5,8,27])) (.leaf ![0,2,5,7,8,41])) (.leaf ![0,12,3,5,8,28])) (.leaf ![5,14,0,8,19,30])) (.leaf ![0,1,3,7,8,14])) (.leaf ![3,43,1,8,24,38]))
theorem ok0bbabbaaababab : confirms t0bbabbaaababab g0bbabbaaababab = true := by decide +kernel
def t0bbabbaaababa : Tree := .split 8 43 t0bbabbaaababaa t0bbabbaaababab
theorem ok0bbabbaaababa : confirms t0bbabbaaababa g0bbabbaaababa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaababaa,ok0bbabbaaababab⟩
def g0bbabbaaababb : G := neqEdge g0bbabbaaabab 8 13
def t0bbabbaaababb : Tree := (.leaf ![8,13,1,3,7,14])
theorem ok0bbabbaaababb : confirms t0bbabbaaababb g0bbabbaaababb = true := by decide +kernel
def t0bbabbaaabab : Tree := .split 8 13 t0bbabbaaababa t0bbabbaaababb
theorem ok0bbabbaaabab : confirms t0bbabbaaabab g0bbabbaaabab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaababa,ok0bbabbaaababb⟩
def t0bbabbaaaba : Tree := .split 3 8 t0bbabbaaabaa t0bbabbaaabab
theorem ok0bbabbaaaba : confirms t0bbabbaaaba g0bbabbaaaba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaabaa,ok0bbabbaaabab⟩
def g0bbabbaaabb : G := neqEdge g0bbabbaaab 2 44
def t0bbabbaaabb : Tree := (.leaf ![2,44,7,8,14,41])
theorem ok0bbabbaaabb : confirms t0bbabbaaabb g0bbabbaaabb = true := by decide +kernel
def t0bbabbaaab : Tree := .split 2 44 t0bbabbaaaba t0bbabbaaabb
theorem ok0bbabbaaab : confirms t0bbabbaaab g0bbabbaaab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaaba,ok0bbabbaaabb⟩
def t0bbabbaaa : Tree := .split 7 8 t0bbabbaaaa t0bbabbaaab
theorem ok0bbabbaaa : confirms t0bbabbaaa g0bbabbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaaa,ok0bbabbaaab⟩
def g0bbabbaab : G := neqEdge g0bbabbaa 8 9
def t0bbabbaab : Tree := (.split 2 12 (.split 1 2 (.split 5 14 (.split 5 34 (.split 9 17 (.split 1 42 (.split 0 3 (.split 5 24 (.split 1 40 (.split 1 44 (.split 5 6 (.split 5 25 (.split 5 26 (.split 7 38 (.leaf ![1,5,7,8,9,31]) (.leaf ![7,38,0,1,5,13])) (.leaf ![5,26,1,8,9,41])) (.leaf ![5,25,1,8,9,31])) (.leaf ![5,6,0,1,37,43])) (.leaf ![1,44,5,8,35,38])) (.leaf ![1,40,5,8,9,41])) (.leaf ![5,24,1,8,9,37])) (.leaf ![0,3,1,5,7,13])) (.leaf ![1,42,8,9,26,41])) (.leaf ![9,17,1,8,24,31])) (.leaf ![5,34,1,8,19,41])) (.leaf ![5,14,1,8,19,30])) (.leaf ![1,2,3,7,13,14])) (.leaf ![2,12,8,9,14,41]))
theorem ok0bbabbaab : confirms t0bbabbaab g0bbabbaab = true := by decide +kernel
def t0bbabbaa : Tree := .split 8 9 t0bbabbaaa t0bbabbaab
theorem ok0bbabbaa : confirms t0bbabbaa g0bbabbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaaa,ok0bbabbaab⟩
def g0bbabbab : G := neqEdge g0bbabba 8 16
def t0bbabbab : Tree := (.leaf ![8,16,1,14,19,30])
theorem ok0bbabbab : confirms t0bbabbab g0bbabbab = true := by decide +kernel
def t0bbabba : Tree := .split 8 16 t0bbabbaa t0bbabbab
theorem ok0bbabba : confirms t0bbabba g0bbabba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabbaa,ok0bbabbab⟩
def g0bbabbb : G := neqEdge g0bbabb 14 15
def t0bbabbb : Tree := (.split 1 15 (.split 4 10 (.split 3 29 (.split 4 19 (.split 3 32 (.split 3 41 (.split 3 16 (.split 4 11 (.split 4 12 (.split 4 17 (.leaf ![1,3,4,9,24,38]) (.leaf ![4,17,1,3,8,26])) (.leaf ![4,12,1,3,14,33])) (.leaf ![4,11,1,3,13,14])) (.leaf ![3,16,1,11,14,33])) (.leaf ![3,41,1,4,8,34])) (.leaf ![3,32,1,4,13,38])) (.leaf ![4,19,1,14,16,30])) (.leaf ![3,29,1,4,7,13])) (.leaf ![4,10,1,14,16,30])) (.leaf ![1,15,14,16,19,30]))
theorem ok0bbabbb : confirms t0bbabbb g0bbabbb = true := by decide +kernel
def t0bbabb : Tree := .split 14 15 t0bbabba t0bbabbb
theorem ok0bbabb : confirms t0bbabb g0bbabb = true := Bool.and_eq_true_iff.mpr ⟨ok0bbabba,ok0bbabbb⟩
def t0bbab : Tree := .split 15 16 t0bbaba t0bbabb
theorem ok0bbab : confirms t0bbab g0bbab = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaba,ok0bbabb⟩
def t0bba : Tree := .split 14 16 t0bbaa t0bbab
theorem ok0bba : confirms t0bba g0bba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbaa,ok0bbab⟩
def g0bbb : G := neqEdge g0bb 1 39
def g0bbba : G := eqEdge g0bbb 26 28
def g0bbbaa : G := eqEdge g0bbba 26 31
def g0bbbaaa : G := eqEdge g0bbbaa 29 33
def g0bbbaaaa : G := eqEdge g0bbbaaa 29 35
def g0bbbaaaaa : G := eqEdge g0bbbaaaa 29 36
def g0bbbaaaaaa : G := eqEdge g0bbbaaaaa 30 32
def g0bbbaaaaaaa : G := eqEdge g0bbbaaaaaa 30 34
def g0bbbaaaaaaaa : G := eqEdge g0bbbaaaaaaa 29 30
def t0bbbaaaaaaaa : Tree := (.split 19 22 (.split 26 29 (.split 17 19 (.split 14 16 (.split 0 1 (.split 0 2 (.split 0 3 (.leaf ![0,14,17,24,26,39]) (.leaf ![0,3,13,14,26,38])) (.leaf ![0,2,13,14,26,38])) (.leaf ![0,1,13,14,26,38])) (.split 15 16 (.split 1 15 (.split 0 1 (.split 0 3 (.split 4 11 (.split 4 5 (.split 4 6 (.leaf ![0,4,9,26,37,42]) (.leaf ![4,6,0,26,37,43])) (.leaf ![4,5,0,9,26,37])) (.leaf ![4,11,0,13,14,26])) (.leaf ![0,3,4,13,14,26])) (.leaf ![0,1,11,13,14,26])) (.leaf ![1,15,8,17,26,39])) (.split 14 15 (.split 0 1 (.split 0 2 (.leaf ![0,8,14,17,26,41]) (.leaf ![0,2,7,13,14,26])) (.leaf ![0,1,7,13,14,26])) (.split 4 10 (.split 4 11 (.split 0 3 (.leaf ![0,4,6,26,37,43]) (.leaf ![0,3,4,7,13,26])) (.leaf ![4,11,14,15,16,26])) (.leaf ![4,10,14,15,16,26]))))) (.leaf ![17,19,1,8,26,39])) (.split 0 21 (.split 0 41 (.leaf ![0,5,7,26,29,44]) (.leaf ![0,41,2,7,26,29])) (.leaf ![0,21,6,26,29,42]))) (.leaf ![19,22,1,8,29,39]))
theorem ok0bbbaaaaaaaa : confirms t0bbbaaaaaaaa g0bbbaaaaaaaa = true := by decide +kernel
def g0bbbaaaaaaab : G := neqEdge g0bbbaaaaaaa 29 30
def t0bbbaaaaaaab : Tree := (.split 0 29 (.split 0 3 (.split 0 17 (.split 0 19 (.split 1 4 (.split 1 10 (.split 1 11 (.split 1 18 (.leaf ![0,1,9,24,26,39]) (.leaf ![1,18,0,16,30,37])) (.leaf ![1,11,0,13,14,30])) (.leaf ![1,10,0,16,30,38])) (.leaf ![1,4,0,13,14,30])) (.leaf ![0,19,1,8,30,39])) (.leaf ![0,17,1,8,26,39])) (.leaf ![0,3,4,13,14,30])) (.leaf ![0,29,11,13,14,30]))
theorem ok0bbbaaaaaaab : confirms t0bbbaaaaaaab g0bbbaaaaaaab = true := by decide +kernel
def t0bbbaaaaaaa : Tree := .split 29 30 t0bbbaaaaaaaa t0bbbaaaaaaab
theorem ok0bbbaaaaaaa : confirms t0bbbaaaaaaa g0bbbaaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaaaaaaa,ok0bbbaaaaaaab⟩
def g0bbbaaaaaab : G := neqEdge g0bbbaaaaaa 30 34
def t0bbbaaaaaab : Tree := (.leaf ![30,34,1,8,19,39])
theorem ok0bbbaaaaaab : confirms t0bbbaaaaaab g0bbbaaaaaab = true := by decide +kernel
def t0bbbaaaaaa : Tree := .split 30 34 t0bbbaaaaaaa t0bbbaaaaaab
theorem ok0bbbaaaaaa : confirms t0bbbaaaaaa g0bbbaaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaaaaaa,ok0bbbaaaaaab⟩
def g0bbbaaaaab : G := neqEdge g0bbbaaaaa 30 32
def t0bbbaaaaab : Tree := (.leaf ![30,32,1,8,19,39])
theorem ok0bbbaaaaab : confirms t0bbbaaaaab g0bbbaaaaab = true := by decide +kernel
def t0bbbaaaaa : Tree := .split 30 32 t0bbbaaaaaa t0bbbaaaaab
theorem ok0bbbaaaaa : confirms t0bbbaaaaa g0bbbaaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaaaaa,ok0bbbaaaaab⟩
def g0bbbaaaab : G := neqEdge g0bbbaaaa 29 36
def t0bbbaaaab : Tree := (.leaf ![29,36,1,8,22,39])
theorem ok0bbbaaaab : confirms t0bbbaaaab g0bbbaaaab = true := by decide +kernel
def t0bbbaaaa : Tree := .split 29 36 t0bbbaaaaa t0bbbaaaab
theorem ok0bbbaaaa : confirms t0bbbaaaa g0bbbaaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaaaa,ok0bbbaaaab⟩
def g0bbbaaab : G := neqEdge g0bbbaaa 29 35
def t0bbbaaab : Tree := (.leaf ![29,35,1,8,22,39])
theorem ok0bbbaaab : confirms t0bbbaaab g0bbbaaab = true := by decide +kernel
def t0bbbaaa : Tree := .split 29 35 t0bbbaaaa t0bbbaaab
theorem ok0bbbaaa : confirms t0bbbaaa g0bbbaaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaaa,ok0bbbaaab⟩
def g0bbbaab : G := neqEdge g0bbbaa 29 33
def t0bbbaab : Tree := (.leaf ![29,33,1,8,22,39])
theorem ok0bbbaab : confirms t0bbbaab g0bbbaab = true := by decide +kernel
def t0bbbaa : Tree := .split 29 33 t0bbbaaa t0bbbaab
theorem ok0bbbaa : confirms t0bbbaa g0bbbaa = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaaa,ok0bbbaab⟩
def g0bbbab : G := neqEdge g0bbba 26 31
def t0bbbab : Tree := (.leaf ![26,31,1,8,17,39])
theorem ok0bbbab : confirms t0bbbab g0bbbab = true := by decide +kernel
def t0bbba : Tree := .split 26 31 t0bbbaa t0bbbab
theorem ok0bbba : confirms t0bbba g0bbba = true := Bool.and_eq_true_iff.mpr ⟨ok0bbbaa,ok0bbbab⟩
def g0bbbb : G := neqEdge g0bbb 26 28
def t0bbbb : Tree := (.leaf ![26,28,1,8,17,39])
theorem ok0bbbb : confirms t0bbbb g0bbbb = true := by decide +kernel
def t0bbb : Tree := .split 26 28 t0bbba t0bbbb
theorem ok0bbb : confirms t0bbb g0bbb = true := Bool.and_eq_true_iff.mpr ⟨ok0bbba,ok0bbbb⟩
def t0bb : Tree := .split 1 39 t0bba t0bbb
theorem ok0bb : confirms t0bb g0bb = true := Bool.and_eq_true_iff.mpr ⟨ok0bba,ok0bbb⟩
def t0b : Tree := .split 1 8 t0ba t0bb
theorem ok0b : confirms t0b g0b = true := Bool.and_eq_true_iff.mpr ⟨ok0ba,ok0bb⟩
def t0 : Tree := .split 8 39 t0a t0b
theorem ok0 : confirms t0 g0 = true := Bool.and_eq_true_iff.mpr ⟨ok0a,ok0b⟩
end BoardTree
