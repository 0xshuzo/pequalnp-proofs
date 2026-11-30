import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92652.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4277074664 * 2 ^ 32 + 4272466048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [15, 19]⟩], 20⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 15 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92652.Control
