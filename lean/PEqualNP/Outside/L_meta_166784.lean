import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166784_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166784 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437808076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166784_aux.witness, PEqualNP.Outside.L_meta_166784_aux.h_fan, by decide +kernel, by decide +kernel⟩
