import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115181.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0eae0eae0aaa0 * 2 ^ 64 + 0xece0a8a0e8e0a8a0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115181.Control
