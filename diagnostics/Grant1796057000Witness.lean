import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115200.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0eae0ece0e0a0 * 2 ^ 64 + 0xeee0eae0ece0a0a0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [7, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115200.Control
