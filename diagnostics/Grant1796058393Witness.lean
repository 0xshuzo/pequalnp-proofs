import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114848.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeac8eac0eac80000 * 2 ^ 64 + 0xeac8eac0a8880000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114848.Control
