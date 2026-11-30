import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114709.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaaeaaaeaaa0000 * 2 ^ 64 + 0xeaaaaaaac8800000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114709.Control
