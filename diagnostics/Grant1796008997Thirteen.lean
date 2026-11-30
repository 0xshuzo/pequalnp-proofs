import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86129.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 4007700608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 13 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_86129.Control
