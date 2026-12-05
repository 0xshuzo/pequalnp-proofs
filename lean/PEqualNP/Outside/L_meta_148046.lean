import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.and, [2, 1]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148046_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374898414816116928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148046_aux.witness, PEqualNP.Outside.L_meta_148046_aux.h_fan, by decide +kernel, by decide +kernel⟩
