import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.and, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148095_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263506551089320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148095_aux.witness, PEqualNP.Outside.L_meta_148095_aux.h_fan, by decide +kernel, by decide +kernel⟩
