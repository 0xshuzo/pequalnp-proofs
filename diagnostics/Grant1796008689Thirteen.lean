import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86769.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 13 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_86769.Control
