import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141991_aux

theorem PEqualNP.Outside.L_meta_141991 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225180840361983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141991_aux.witness, PEqualNP.Outside.L_meta_141991_aux.h_fan, by decide,
    by decide +kernel⟩
