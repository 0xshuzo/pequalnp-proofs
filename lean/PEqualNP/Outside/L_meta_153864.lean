import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153864_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854652849920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153864_aux.witness, PEqualNP.Outside.L_meta_153864_aux.h_fan, by decide +kernel, by decide +kernel⟩
