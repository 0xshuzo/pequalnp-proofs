import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_96905.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4008241280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [15, 19]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_96905.Control
