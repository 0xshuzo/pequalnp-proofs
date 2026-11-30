import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89133.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 4004044928) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [12, 18]⟩], 19⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 14 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_89133.Control
