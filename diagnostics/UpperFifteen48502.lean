import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48502.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [18, 19]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48502.Control
