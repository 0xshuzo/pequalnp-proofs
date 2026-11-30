import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92806.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276676840 * 2 ^ 32 + 4270366720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 12 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92806.Control
