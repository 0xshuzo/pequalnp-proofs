import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166521_aux

theorem PEqualNP.Outside.L_meta_166521 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57632829551198400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166521_aux.witness, PEqualNP.Outside.L_meta_166521_aux.h_fan, by decide,
    by decide +kernel⟩
