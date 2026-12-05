import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158517_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158517 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35184372150272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158517_aux.witness, PEqualNP.Outside.L_meta_158517_aux.h_fan, by decide +kernel, by decide +kernel⟩
