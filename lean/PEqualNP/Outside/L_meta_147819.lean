import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [0, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147819_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382556921770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147819_aux.witness, PEqualNP.Outside.L_meta_147819_aux.h_fan, by decide +kernel, by decide +kernel⟩
