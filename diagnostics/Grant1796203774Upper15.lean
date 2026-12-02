import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48506.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 4206946432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [18, 19]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48506.Control
