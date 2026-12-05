import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165103_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [3, 3]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [11, 9]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165103_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165103 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394388929165262661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165103_aux.witness, PEqualNP.Outside.L_meta_165103_aux.h_fan, by decide +kernel, by decide +kernel⟩
