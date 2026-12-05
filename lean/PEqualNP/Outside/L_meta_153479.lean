import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153479_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153479_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555038103339251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153479_aux.witness, PEqualNP.Outside.L_meta_153479_aux.h_fan, by decide +kernel, by decide +kernel⟩
