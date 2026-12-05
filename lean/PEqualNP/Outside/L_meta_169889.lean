import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169889_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169889_aux

theorem PEqualNP.Outside.L_meta_169889 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178197787563349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169889_aux.witness, PEqualNP.Outside.L_meta_169889_aux.h_fan, by decide,
    by decide +kernel⟩
