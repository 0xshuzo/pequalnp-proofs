import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152887_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152887_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16176929865281306624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152887_aux.witness, PEqualNP.Outside.L_meta_152887_aux.h_fan, by decide, by decide +kernel⟩
