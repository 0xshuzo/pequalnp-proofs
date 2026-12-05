import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168515_aux

theorem PEqualNP.Outside.L_meta_168515 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168515_aux.witness, PEqualNP.Outside.L_meta_168515_aux.h_fan, by decide,
    by decide +kernel⟩
