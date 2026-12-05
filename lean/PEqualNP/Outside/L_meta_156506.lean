import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156506_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156506 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727538084802805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156506_aux.witness, PEqualNP.Outside.L_meta_156506_aux.h_fan, by decide +kernel, by decide +kernel⟩
