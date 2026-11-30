import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115057.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeaa8eaaae8a8 * 2 ^ 64 + 0xeaeac888eaaac888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115057.Control
