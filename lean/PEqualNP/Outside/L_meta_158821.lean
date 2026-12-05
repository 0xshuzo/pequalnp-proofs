import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 3]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [11, 7]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158821_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158821 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413191965278994432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158821_aux.witness, PEqualNP.Outside.L_meta_158821_aux.h_fan, by decide +kernel, by decide +kernel⟩
