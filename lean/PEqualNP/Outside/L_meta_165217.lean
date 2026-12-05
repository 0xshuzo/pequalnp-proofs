import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165217

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [0, 1] },
        { op := GateOp.or, inputs := [6, 4] },
        { op := GateOp.not, inputs := [7] },
        { op := GateOp.or, inputs := [3, 8] },
        { op := GateOp.not, inputs := [5] },
        { op := GateOp.and, inputs := [10, 9] } ],
    output := 11 }

end PEqualNP.Outside.L_meta_165217

theorem PEqualNP.Outside.L_meta_165217 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (4278255377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165217.witness, ?_⟩
  constructor
  · unfold PEqualNP.MetaComplexity.FanInTwo
    intro g hg
    simp [PEqualNP.Outside.L_meta_165217.witness] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
    · exact ⟨by simp, by decide⟩
  · constructor
    · decide
    · decide
