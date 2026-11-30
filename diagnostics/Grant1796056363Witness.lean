import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115340.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeae8eae8eae8aa00 * 2 ^ 64 + 0xeae8aaa8eae8aa00) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115340.Control
