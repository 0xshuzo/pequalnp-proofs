import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [10, 1]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166902_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166902 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762110200106120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166902_aux.witness, PEqualNP.Outside.L_meta_166902_aux.h_fan, by decide +kernel, by decide +kernel⟩
