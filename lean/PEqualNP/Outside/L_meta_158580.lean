import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 6]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158580_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158580 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2013265919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158580_aux.witness, PEqualNP.Outside.L_meta_158580_aux.h_fan, by decide +kernel, by decide +kernel⟩
