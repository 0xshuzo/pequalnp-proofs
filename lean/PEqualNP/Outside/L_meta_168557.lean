import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [2, 1]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168557_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168557 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (267181325611776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168557_aux.witness, PEqualNP.Outside.L_meta_168557_aux.h_fan, by decide +kernel, by decide +kernel⟩
