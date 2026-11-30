import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115086.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeaaaeac8c800 * 2 ^ 64 + 0xeaeaeaaac8c8c800) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [13, 14]⟩], 15⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 9 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115086.Control
