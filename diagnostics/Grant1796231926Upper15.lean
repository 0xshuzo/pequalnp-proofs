import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48500.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 4007716992) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [17, 16]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [19, 13]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48500.Control
