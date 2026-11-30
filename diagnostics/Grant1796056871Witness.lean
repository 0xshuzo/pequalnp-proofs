import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115219.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeeeaeaeaeec0eac0 * 2 ^ 64 + 0xeeeaeaeaee000000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 9 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115219.Control
