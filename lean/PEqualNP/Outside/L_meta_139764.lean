import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139764_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_139764_aux

theorem PEqualNP.Outside.L_meta_139764 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787219346079110485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_139764_aux.witness, PEqualNP.Outside.L_meta_139764_aux.h_fan, by decide,
    by decide +kernel⟩
