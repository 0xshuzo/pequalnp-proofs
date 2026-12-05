import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167651_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.and, [10, 7]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167651_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167651 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576460752303423488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167651_aux.witness, PEqualNP.Outside.L_meta_167651_aux.h_fan, by decide +kernel, by decide +kernel⟩
