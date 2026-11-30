import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114649.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaae8a8ea88c888 * 2 ^ 64 + 0xeaaaa8a8ea888888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 11 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114649.Control
