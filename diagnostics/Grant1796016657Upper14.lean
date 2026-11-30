import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90579.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4209035392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [18, 13]⟩], 19⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 14 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_90579.Control
