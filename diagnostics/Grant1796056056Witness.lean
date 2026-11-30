import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115366.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaea00eac8ea00 * 2 ^ 64 + 0xeac8ea00c8c8c800) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115366.Control
