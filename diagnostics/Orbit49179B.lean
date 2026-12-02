import PEqualNP.Defs
namespace D5First49179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6→Bool) := Nat.testBit (4276676736*2^32+3939033088) (∑i : Fin 6, if x i then 2^(i:Nat) else 0)
def p : Fin 10 → Fin 6 → Fin 6 := ![![0,1,2,3,4,5],
  ![0,2,1,4,3,5],
  ![1,0,3,2,4,5],
  ![1,3,0,4,2,5],
  ![2,0,4,1,3,5],
  ![2,4,0,3,1,5],
  ![3,1,4,0,2,5],
  ![3,4,1,2,0,5],
  ![4,2,3,0,1,5],
  ![4,3,2,1,0,5]]
def repPair (a b : Fin 6) := a=0 ∧ (b=1 ∨ b=3 ∨ b=5)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem symmetric : ∀k : Fin 10,∀x : Fin 6 → Bool,target (x ∘ p k)=target x := by decide +kernel
theorem pairs : ∀a b : Fin 6,a≠b → ∃k : Fin 10,repPair (p k a) (p k b) ∨ repPair (p k b) (p k a) := by
  unfold repPair
  decide +kernel
theorem singles : ∀a : Fin 6,∃ k : Fin 10,p k a=0 ∨ p k a=5 := by decide +kernel
theorem groups : ∀k : Fin 10, Function.Bijective (p k) := by
  intro k
  constructor
  · exact (show ∀k : Fin 10,∀a b,p k a=p k b → a=b by decide +kernel) k
  · exact (show ∀k : Fin 10,∀b,∃a,p k a=b by decide +kernel) k
end D5First49179
