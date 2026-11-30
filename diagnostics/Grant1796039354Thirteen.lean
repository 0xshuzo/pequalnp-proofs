import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92401.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808424 * 2 ^ 32 + 4005611648) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 13 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92401.Control
