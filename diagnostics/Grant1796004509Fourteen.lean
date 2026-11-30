import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92618.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808360 * 2 ^ 32 + 3939035264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [18, 15]⟩], 19⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 14 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92618.Control
