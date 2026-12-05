import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 4]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159274_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159274 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914837267633527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159274_aux.witness, PEqualNP.Outside.L_meta_159274_aux.h_fan, by decide +kernel, by decide +kernel⟩
