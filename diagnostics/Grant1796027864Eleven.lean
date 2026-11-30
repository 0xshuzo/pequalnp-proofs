import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72653.Control

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [19, 18]⟩], 20⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497967 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 11 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.L_meta_72653.Control
