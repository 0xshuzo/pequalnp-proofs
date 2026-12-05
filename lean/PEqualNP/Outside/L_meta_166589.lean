import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166589_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166589 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730845210276855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166589_aux.witness, PEqualNP.Outside.L_meta_166589_aux.h_fan, by decide +kernel, by decide +kernel⟩
