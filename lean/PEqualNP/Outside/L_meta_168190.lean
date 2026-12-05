import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168190_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168190_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4035225262902738943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168190_aux.witness, PEqualNP.Outside.L_meta_168190_aux.h_fan, by decide +kernel, by decide +kernel⟩
