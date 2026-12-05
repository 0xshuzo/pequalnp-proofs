import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [10, 0]⟩,
    ⟨GateOp.and, [1, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158393_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982909137389704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158393_aux.witness, PEqualNP.Outside.L_meta_158393_aux.h_fan, by decide +kernel, by decide +kernel⟩
