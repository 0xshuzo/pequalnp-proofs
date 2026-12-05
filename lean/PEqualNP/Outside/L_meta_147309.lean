import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147309_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147309_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147309 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14956401100860624655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147309_aux.witness, PEqualNP.Outside.L_meta_147309_aux.h_fan, by decide +kernel, by decide +kernel⟩
