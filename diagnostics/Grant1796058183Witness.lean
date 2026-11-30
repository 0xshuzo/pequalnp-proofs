import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114594.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaac888e8a8c888 * 2 ^ 64 + 0xeaaac08000000000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114594.Control
