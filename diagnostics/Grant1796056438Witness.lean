import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115246.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaaeaaaeaaa0000 * 2 ^ 64 + 0xeaaa0000e8a80000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115246.Control
