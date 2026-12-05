import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164691_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [5, 3]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164691_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164691 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226349115152856051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164691_aux.witness, PEqualNP.Outside.L_meta_164691_aux.h_fan, by decide +kernel, by decide +kernel⟩
