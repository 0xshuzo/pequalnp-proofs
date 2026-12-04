import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48502.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 15]⟩], 21⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 16 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48502.Control
