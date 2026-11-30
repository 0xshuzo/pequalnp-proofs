import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115228.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaac888eaaa8888 * 2 ^ 64 + 0xeaaac888eaa88888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115228.Control
