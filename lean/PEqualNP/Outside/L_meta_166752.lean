import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166752_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [1, 0]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [6, 9]⟩,
    ⟨GateOp.or, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166752_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166752 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178195788859613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166752_aux.witness, PEqualNP.Outside.L_meta_166752_aux.h_fan, by decide +kernel, by decide +kernel⟩
