import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114371.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeac8e000e8c8e000 * 2 ^ 64 + 0xea88e000e888e000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 4]⟩, ⟨.or, [9, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 12 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114371.Control
