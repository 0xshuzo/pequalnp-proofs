import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49219.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276676744 * 2 ^ 32 + 4171810944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [18, 6]⟩, ⟨.and, [19, 17]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_49219.Control
