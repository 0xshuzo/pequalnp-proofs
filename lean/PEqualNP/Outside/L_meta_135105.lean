import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_135105

def witness : Circuit := ⟨[
  ⟨.or, [1, 3]⟩, ⟨.and, [10, 5]⟩,
  ⟨.or, [0, 2]⟩, ⟨.and, [12, 6]⟩,
  ⟨.or, [2, 3]⟩, ⟨.and, [14, 7]⟩,
  ⟨.or, [0, 1]⟩, ⟨.and, [16, 8]⟩,
  ⟨.or, [11, 13]⟩, ⟨.or, [15, 17]⟩,
  ⟨.or, [18, 19]⟩, ⟨.or, [20, 9]⟩, ⟨.not, [21]⟩
], 22⟩

end PEqualNP.Outside.L_meta_135105

theorem PEqualNP.Outside.L_meta_135105 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065733 (5 * i.val + j.val)) C) := by
  let witness := PEqualNP.Outside.L_meta_135105.witness
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [witness, PEqualNP.Outside.L_meta_135105.witness, FanInTwo]
  · unfold NestedCover.ReadsBack
    intro k hk
    have bound : k < 13 := hk
    interval_cases k <;> simp [witness, PEqualNP.Outside.L_meta_135105.witness, NestedCover.gateAt]
