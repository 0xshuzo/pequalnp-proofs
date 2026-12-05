import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [10, 4]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167393_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027746565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167393_aux.witness, PEqualNP.Outside.L_meta_167393_aux.h_fan, by decide +kernel, by decide +kernel⟩
