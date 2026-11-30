import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114373.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeac8e8c8eac00000 * 2 ^ 64 + 0xeac8a888eac00000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114373.Control
