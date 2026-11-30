import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115147.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0e8e0eee0a8a0 * 2 ^ 64 + 0xeee0e0e0eea0a0a0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115147.Control
