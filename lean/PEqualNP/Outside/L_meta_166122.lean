import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166122_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166122 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527687376705552383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166122_aux.witness, PEqualNP.Outside.L_meta_166122_aux.h_fan, by decide +kernel, by decide +kernel⟩
