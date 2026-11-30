import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73459.Control

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [18, 14]⟩], 19⟩

theorem result : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618209 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj
    change j < 10 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.L_meta_73459.Control
