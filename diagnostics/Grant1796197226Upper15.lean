import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48504.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 3941124224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [19, 15]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_48504.Control
