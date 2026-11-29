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
def g0b : G := neqEdge g0 8 39
def g0ba : G := eqEdge g0b 1 8
def g0baa : G := eqEdge g0ba 14 15
def g0baaa : G := eqEdge g0baa 13 41
def g0baaaa : G := eqEdge g0baaa 14 16
def t0baaaa : Tree := (.split 1 3 (.split 1 9 (.split 2 40 (.split 7 38 (.split 13 24 (.split 12 39 (.split 5 14 (.split 5 26 (.split 0 1 (.leaf ![0,2,5,7,13,43]) (.leaf ![0,1,5,7,13,42])) (.leaf ![5,26,1,12,13,17])) (.leaf ![5,14,1,12,19,30])) (.leaf ![12,39,1,13,14,33])) (.leaf ![13,24,1,2,7,14])) (.leaf ![7,38,1,2,13,14])) (.leaf ![2,40,1,7,13,14])) (.leaf ![1,9,2,13,14,38])) (.leaf ![1,3,7,13,14,40]))
theorem ok0baaaa : confirms t0baaaa g0baaaa = true := by decide +kernel
end BoardTree
