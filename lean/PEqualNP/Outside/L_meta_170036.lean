import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170036_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176652004884480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170036_aux.witness, PEqualNP.Outside.L_meta_170036_aux.h_fan, by decide +kernel, by decide +kernel⟩
