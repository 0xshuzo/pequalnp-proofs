import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170383_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_170383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216773484332449792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170383_aux.witness, PEqualNP.Outside.L_meta_170383_aux.h_fan, by decide, by decide +kernel⟩
