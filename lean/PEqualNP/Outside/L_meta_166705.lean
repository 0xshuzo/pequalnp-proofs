import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166705_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 3]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166705_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166705 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323144087470071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166705_aux.witness, PEqualNP.Outside.L_meta_166705_aux.h_fan, by decide +kernel, by decide +kernel⟩
