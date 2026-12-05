import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [5, 5]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166130_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166130 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589754101930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166130_aux.witness, PEqualNP.Outside.L_meta_166130_aux.h_fan, by decide +kernel, by decide +kernel⟩
