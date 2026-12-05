import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165761_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165761_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165761 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537960146250410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165761_aux.witness, PEqualNP.Outside.L_meta_165761_aux.h_fan, by decide +kernel, by decide +kernel⟩
