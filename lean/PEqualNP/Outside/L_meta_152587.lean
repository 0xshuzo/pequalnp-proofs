import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [9, 6]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152587_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495726432911612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152587_aux.witness, PEqualNP.Outside.L_meta_152587_aux.h_fan, by decide +kernel, by decide +kernel⟩
