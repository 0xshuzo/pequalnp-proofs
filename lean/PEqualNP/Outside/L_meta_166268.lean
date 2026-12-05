import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166268_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166268 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67553995852698965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166268_aux.witness, PEqualNP.Outside.L_meta_166268_aux.h_fan, by decide +kernel, by decide +kernel⟩
