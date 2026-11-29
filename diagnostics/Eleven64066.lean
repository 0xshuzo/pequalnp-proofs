import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64066.Control

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [19, 17]⟩], 20⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17310950 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 11 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.L_meta_64066.Control
