import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157781_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [2, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157781_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157781 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17508573660954292464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157781_aux.witness, PEqualNP.Outside.L_meta_157781_aux.h_fan, by decide +kernel, by decide +kernel⟩
