import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115081.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeaaaeaaaeaaa * 2 ^ 64 + 0xeae8ea00ea88ea00) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115081.Control
