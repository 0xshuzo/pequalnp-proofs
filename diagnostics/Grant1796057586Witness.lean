import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115193.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0eae0eae0eae0 * 2 ^ 64 + 0xeec0aa80eac0aa00) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115193.Control
