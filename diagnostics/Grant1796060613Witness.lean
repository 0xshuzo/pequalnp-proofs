import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115059.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeaa8eaaaea00 * 2 ^ 64 + 0xeaeaea00eaaaea00) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115059.Control
