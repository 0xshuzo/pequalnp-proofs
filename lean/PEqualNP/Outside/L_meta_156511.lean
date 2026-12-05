import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156511_aux

theorem PEqualNP.Outside.L_meta_156511 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225746375938278178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156511_aux.witness, PEqualNP.Outside.L_meta_156511_aux.h_fan, by decide,
    by decide +kernel⟩
