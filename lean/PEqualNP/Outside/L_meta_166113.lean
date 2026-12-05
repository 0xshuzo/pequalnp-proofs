import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166113_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719170956262440959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166113_aux.witness, PEqualNP.Outside.L_meta_166113_aux.h_fan, by decide +kernel, by decide +kernel⟩
