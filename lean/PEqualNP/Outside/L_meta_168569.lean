import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [9, 1]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168569_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168569 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4295032833 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168569_aux.witness, PEqualNP.Outside.L_meta_168569_aux.h_fan, by decide +kernel, by decide +kernel⟩
