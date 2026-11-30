import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93195.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276813000 * 2 ^ 32 + 4242581504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 12 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_93195.Control
