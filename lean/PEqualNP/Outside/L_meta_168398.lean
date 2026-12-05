import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [12, 7]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168398_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818674919383200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168398_aux.witness, PEqualNP.Outside.L_meta_168398_aux.h_fan, by decide +kernel, by decide +kernel⟩
