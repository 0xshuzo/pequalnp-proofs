import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49179.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [19, 12]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_49179.Control
