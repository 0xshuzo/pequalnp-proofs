import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48430.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [18, 19]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48430.Control
