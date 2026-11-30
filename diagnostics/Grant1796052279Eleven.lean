import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114485.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaa8aaa8e8a8a8a8 * 2 ^ 64 + 0xeaa8aaa8e888a888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114485.Control
