import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114566.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaac880eaaa0000 * 2 ^ 64 + 0xeaaac88000000000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114566.Control
