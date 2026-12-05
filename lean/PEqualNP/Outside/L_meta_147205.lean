import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147205_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 4]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.or, [10, 6]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147205_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147205 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462942330224640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147205_aux.witness, PEqualNP.Outside.L_meta_147205_aux.h_fan, by decide +kernel, by decide +kernel⟩
