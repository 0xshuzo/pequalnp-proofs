import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93045.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4008241152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 13 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_93045.Control
