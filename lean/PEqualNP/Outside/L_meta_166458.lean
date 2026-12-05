import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166458_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166458 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7489318983279011823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166458_aux.witness, PEqualNP.Outside.L_meta_166458_aux.h_fan, by decide +kernel, by decide +kernel⟩
