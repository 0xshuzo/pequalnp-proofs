import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147585_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147585 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (859832319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147585_aux.witness, PEqualNP.Outside.L_meta_147585_aux.h_fan, by decide +kernel, by decide +kernel⟩
