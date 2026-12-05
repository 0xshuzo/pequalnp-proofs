import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150085_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150085_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150085 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176652004925610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150085_aux.witness, PEqualNP.Outside.L_meta_150085_aux.h_fan, by decide +kernel, by decide +kernel⟩
