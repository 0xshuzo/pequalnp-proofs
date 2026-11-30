import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114552.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 7 → Bool) → Bool := fun x : Fin 7 → Bool => Nat.testBit (0xeaaaaaaaeaa8aaa8 * 2 ^ 64 + 0xeaaaaaaa88888888) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem mono : Monotone2 witness := by simp [Monotone2, witness]
theorem cost : witness.size = 10 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_114552.Control
