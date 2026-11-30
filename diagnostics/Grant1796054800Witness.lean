import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114603.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaac888eaa00000 * 2 ^ 64 + 0xeaaac888aaa00000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114603.Control
