import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157756_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.and, [9, 0]⟩,
    ⟨GateOp.and, [10, 1]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157756_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157756 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9802234156913000448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157756_aux.witness, PEqualNP.Outside.L_meta_157756_aux.h_fan, by decide +kernel, by decide +kernel⟩
