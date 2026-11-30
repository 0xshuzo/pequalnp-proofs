import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114538.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaaaaaac8888888 * 2 ^ 64 + 0xeaa0aaa000000000) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114538.Control
