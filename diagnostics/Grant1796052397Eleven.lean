import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114857.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeac8eac0eac8e0c0 * 2 ^ 64 + 0xeac8e0c0eac0e0c0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114857.Control
