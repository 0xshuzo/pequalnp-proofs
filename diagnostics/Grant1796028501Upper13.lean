import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93358.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3939018880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [11, 15]⟩, ⟨.and, [14, 0]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 13 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_93358.Control
