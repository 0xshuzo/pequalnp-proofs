import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166435_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166435 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335040921002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166435_aux.witness, PEqualNP.Outside.L_meta_166435_aux.h_fan, by decide +kernel, by decide +kernel⟩
