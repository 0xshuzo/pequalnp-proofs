import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114902.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeae8e8e8ea00c800 * 2 ^ 64 + 0xeaa8e8a8ea00c800) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [9, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114902.Control
