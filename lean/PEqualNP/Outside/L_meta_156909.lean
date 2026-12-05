import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [11, 2]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156909_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156909 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141147358873313504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156909_aux.witness, PEqualNP.Outside.L_meta_156909_aux.h_fan, by decide +kernel, by decide +kernel⟩
