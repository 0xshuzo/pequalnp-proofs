import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114384.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xe8a8a8a8a8a8a8a8 * 2 ^ 64 + 0xc888880088888800) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114384.Control
