import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70085

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1,2]⟩,⟨.or, [6,7]⟩,⟨.and, [10,11]⟩,⟨.or, [3,4]⟩,⟨.and, [13,8]⟩,⟨.or, [12,14]⟩,⟨.or, [15,5]⟩], 16⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (9739489 : ℕ).testBit (5 * u.val + v.val)) C := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_70085

theorem PEqualNP.Outside.L_meta_70085 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739489 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70085.witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70085.witness]
  · intro j hj
    have small : j < 7 := hj
    interval_cases j <;> decide
