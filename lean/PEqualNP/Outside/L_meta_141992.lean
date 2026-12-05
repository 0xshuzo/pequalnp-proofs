import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141992_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [0, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141992_aux

theorem PEqualNP.Outside.L_meta_141992 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297677057162879008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141992_aux.witness, PEqualNP.Outside.L_meta_141992_aux.h_fan, by decide,
    by decide +kernel⟩
