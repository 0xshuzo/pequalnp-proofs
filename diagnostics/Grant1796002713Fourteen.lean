import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92684.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4006144128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [15, 18]⟩], 19⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 14 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92684.Control
