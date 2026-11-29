import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61842

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1,3]⟩,⟨.or, [2,3]⟩,⟨.and, [10,5]⟩,⟨.and, [11,6]⟩,⟨.or, [12,13]⟩,⟨.and, [7,4]⟩,⟨.or, [14,15]⟩], 16⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (4294688 : ℕ).testBit (5 * u.val + v.val)) C := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_61842

theorem PEqualNP.Outside.L_meta_61842 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4294688 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_61842.witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_61842.witness]
  · intro j hj
    have small : j < 7 := hj
    interval_cases j <;> decide
