import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147455_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147455 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969068787297996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147455_aux.witness, PEqualNP.Outside.L_meta_147455_aux.h_fan, by decide +kernel, by decide +kernel⟩
