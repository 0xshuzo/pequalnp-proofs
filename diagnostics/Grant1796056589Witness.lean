import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115192.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeee0eae0eae0eae0 * 2 ^ 64 + 0xece0a0a0e8e0a0a0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115192.Control
