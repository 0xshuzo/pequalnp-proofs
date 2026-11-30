import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796040909ElevenAux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[⟨.or, [0, 2]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.and, [10, 6]⟩,
  ⟨.and, [11, 7]⟩,
  ⟨.and, [12, 5]⟩,
  ⟨.and, [13, 8]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [16, 17]⟩,
  ⟨.or, [18, 19]⟩], 20⟩

theorem fan : FanInTwo C := by
  simp [FanInTwo, C]

theorem back : ReadsBack 10 C := by
  have all : ∀ j : Fin C.gates.length, ∀ u ∈ (C.gates.get j).inputs, u < 10 + j.val := by decide +kernel
  intro j hj u hu
  apply all ⟨j, hj⟩ u
  simpa [gateAt, List.getD_eq_getElem?_getD, hj] using hu

end PEqualNP.Outside.Grant1796040909ElevenAux

theorem PEqualNP.Outside.Grant1796040909Eleven : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706626 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.Grant1796040909ElevenAux.C, PEqualNP.Outside.Grant1796040909ElevenAux.fan, PEqualNP.Outside.Grant1796040909ElevenAux.back, by decide, by decide +kernel⟩
