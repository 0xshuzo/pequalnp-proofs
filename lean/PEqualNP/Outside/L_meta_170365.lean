import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170365_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362784303469035520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170365_aux.witness, PEqualNP.Outside.L_meta_170365_aux.h_fan, by decide +kernel, by decide +kernel⟩
