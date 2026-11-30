import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115404.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaeaeac8eac8e0c0 * 2 ^ 64 + 0xeaeaeac8eac8c0c0) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_115404.Control
