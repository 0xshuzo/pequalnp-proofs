import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139957_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_139957_aux

theorem PEqualNP.Outside.L_meta_139957 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4289331200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_139957_aux.witness, PEqualNP.Outside.L_meta_139957_aux.h_fan, by decide,
    by decide +kernel⟩
