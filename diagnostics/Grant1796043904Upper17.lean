import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48430.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 17 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48430.Control
