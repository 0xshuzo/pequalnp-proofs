import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115053.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeaa8eaaac888 * 2 ^ 64 + 0xeaaaeaa8eaaac888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115053.Control
