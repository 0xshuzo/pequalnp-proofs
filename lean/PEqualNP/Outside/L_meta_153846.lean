import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153846_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153846_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153846 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16333054649536522922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153846_aux.witness, PEqualNP.Outside.L_meta_153846_aux.h_fan, by decide +kernel, by decide +kernel⟩
