import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115216.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0eae0eee0aaa0 * 2 ^ 64 + 0xeee0eae0eca0a0a0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115216.Control
