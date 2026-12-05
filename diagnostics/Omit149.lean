import PEqualNP.Defs
namespace PEqualNP.Outside.Clb149Controls
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def banks : List (Circuit × Nat) := [
 (⟨[⟨.or,[0,2]⟩,⟨.or,[4,6]⟩,⟨.and,[0,8]⟩,⟨.or,[1,3]⟩,⟨.or,[4,5]⟩,⟨.or,[3,7]⟩,⟨.and,[8,2]⟩,⟨.or,[1,5]⟩,⟨.or,[9,10]⟩,⟨.or,[11,7]⟩,⟨.or,[14,13]⟩,⟨.or,[6,12]⟩,⟨.and,[15,16]⟩,⟨.and,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[4,5]⟩,⟨.or,[0,2]⟩,⟨.or,[0,1]⟩,⟨.or,[1,2]⟩,⟨.or,[9,3]⟩,⟨.or,[6,10]⟩,⟨.and,[7,8]⟩,⟨.and,[9,3]⟩,⟨.and,[6,10]⟩,⟨.and,[11,12]⟩,⟨.or,[7,8]⟩,⟨.or,[13,15]⟩,⟨.and,[16,17]⟩,⟨.or,[14,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[0,1]⟩,⟨.or,[4,5]⟩,⟨.or,[6,2]⟩,⟨.or,[5,6]⟩,⟨.or,[1,2]⟩,⟨.and,[9,11]⟩,⟨.or,[0,3]⟩,⟨.or,[7,10]⟩,⟨.and,[7,8]⟩,⟨.and,[13,9]⟩,⟨.or,[3,12]⟩,⟨.or,[4,14]⟩,⟨.or,[15,16]⟩,⟨.and,[18,17]⟩], 19⟩, 20),
 (⟨[⟨.or,[0,4]⟩,⟨.or,[5,2]⟩,⟨.or,[0,1]⟩,⟨.or,[3,6]⟩,⟨.and,[5,2]⟩,⟨.and,[9,4]⟩,⟨.and,[7,8]⟩,⟨.or,[1,3]⟩,⟨.and,[9,10]⟩,⟨.and,[14,8]⟩,⟨.or,[11,6]⟩,⟨.or,[15,13]⟩,⟨.or,[12,16]⟩,⟨.or,[18,17]⟩], 19⟩, 20),
 (⟨[⟨.or,[4,5]⟩,⟨.and,[0,6]⟩,⟨.or,[1,3]⟩,⟨.or,[5,2]⟩,⟨.and,[9,10]⟩,⟨.or,[8,4]⟩,⟨.and,[7,2]⟩,⟨.or,[0,6]⟩,⟨.or,[9,10]⟩,⟨.or,[11,12]⟩,⟨.or,[0,9]⟩,⟨.or,[13,14]⟩,⟨.and,[17,16]⟩,⟨.and,[18,15]⟩], 19⟩, 20),
 (⟨[⟨.or,[4,6]⟩,⟨.or,[0,3]⟩,⟨.or,[1,2]⟩,⟨.or,[7,2]⟩,⟨.or,[1,5]⟩,⟨.or,[3,9]⟩,⟨.or,[0,7]⟩,⟨.or,[8,2]⟩,⟨.and,[1,5]⟩,⟨.and,[8,10]⟩,⟨.and,[11,14]⟩,⟨.and,[13,12]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[0,3]⟩,⟨.or,[3,6]⟩,⟨.and,[0,3]⟩,⟨.or,[1,7]⟩,⟨.and,[1,8]⟩,⟨.or,[4,6]⟩,⟨.or,[6,2]⟩,⟨.or,[9,5]⟩,⟨.and,[10,4]⟩,⟨.and,[7,13]⟩,⟨.or,[11,14]⟩,⟨.and,[12,2]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[4,6]⟩,⟨.or,[5,2]⟩,⟨.or,[3,5]⟩,⟨.or,[7,8]⟩,⟨.and,[0,7]⟩,⟨.or,[1,3]⟩,⟨.or,[5,7]⟩,⟨.and,[0,9]⟩,⟨.and,[1,3]⟩,⟨.or,[11,12]⟩,⟨.or,[14,15]⟩,⟨.and,[13,2]⟩,⟨.and,[16,10]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.and,[1,5]⟩,⟨.or,[1,5]⟩,⟨.or,[5,2]⟩,⟨.or,[0,2]⟩,⟨.or,[0,8]⟩,⟨.or,[7,6]⟩,⟨.and,[10,9]⟩,⟨.or,[0,7]⟩,⟨.and,[4,11]⟩,⟨.and,[14,12]⟩,⟨.and,[1,6]⟩,⟨.or,[3,13]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[1,3]⟩,⟨.or,[5,6]⟩,⟨.and,[0,6]⟩,⟨.and,[8,2]⟩,⟨.or,[5,2]⟩,⟨.and,[1,3]⟩,⟨.or,[0,6]⟩,⟨.or,[7,5]⟩,⟨.or,[9,4]⟩,⟨.and,[7,11]⟩,⟨.and,[14,13]⟩,⟨.or,[12,10]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[1,3]⟩,⟨.or,[5,2]⟩,⟨.or,[0,6]⟩,⟨.and,[4,2]⟩,⟨.or,[4,6]⟩,⟨.or,[4,8]⟩,⟨.or,[10,9]⟩,⟨.or,[7,8]⟩,⟨.and,[0,11]⟩,⟨.and,[7,12]⟩,⟨.and,[1,3]⟩,⟨.and,[13,14]⟩,⟨.or,[15,16]⟩,⟨.or,[17,18]⟩], 19⟩, 20),
 (⟨[⟨.or,[4,5]⟩,⟨.or,[1,3]⟩,⟨.or,[0,6]⟩,⟨.and,[1,3]⟩,⟨.or,[6,4]⟩,⟨.and,[7,2]⟩,⟨.or,[7,2]⟩,⟨.or,[10,9]⟩,⟨.or,[8,5]⟩,⟨.and,[0,11]⟩,⟨.and,[8,13]⟩,⟨.and,[14,15]⟩,⟨.or,[16,17]⟩,⟨.or,[18,12]⟩], 19⟩, 20)]
def bank (i : Fin 12) : Circuit × Nat := banks.getD i.val (⟨[],0⟩,0)
def onRow (r : Fin 3) (c : Fin 4) : Bool := (362 : Nat).testBit (4*r.val+c.val)
theorem legal (i : Fin 12) : Monotone2 (bank i).1 := by
  fin_cases i <;> simp [bank,banks,Monotone2,List.getD]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem allRows : ∀ i : Fin 12, (bank i).1.size ≤ 14 ∧ (bank i).1.output < 7+(bank i).1.size ∧
    (bank i).2 < 7+(bank i).1.size ∧
    ∀ r : Fin 3, ∀ c : Fin 4, 4*r.val+c.val ≠ i.val →
      (bank i).1.eval (oneEach r c) = onRow r c ∧
      ({(bank i).1 with output := (bank i).2} : Circuit).eval (oneEach r c) = !(onRow r c) := by decide +kernel
end PEqualNP.Outside.Clb149Controls
