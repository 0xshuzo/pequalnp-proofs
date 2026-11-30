import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73823

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73823

open PEqualNP.Outside.L_meta_73823 in
theorem PEqualNP.Outside.L_meta_73823 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689961 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have small : j < 11 := hj
    interval_cases j <;> decide
