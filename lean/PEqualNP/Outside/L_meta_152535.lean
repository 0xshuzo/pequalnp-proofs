import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152535_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462615912644608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152535_aux.witness, PEqualNP.Outside.L_meta_152535_aux.h_fan, by decide, by decide +kernel⟩
