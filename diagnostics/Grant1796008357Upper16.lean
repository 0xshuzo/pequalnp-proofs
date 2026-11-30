import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92652.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => Nat.testBit (4277074664 * 2 ^ 32 + 4272466048) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 18]⟩, ⟨.or, [19, 17]⟩, ⟨.and, [14, 20]⟩], 21⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 16 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_92652.Control
