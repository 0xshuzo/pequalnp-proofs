import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.or, [8, 5]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156290_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_156290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072783169672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156290_aux.witness, PEqualNP.Outside.L_meta_156290_aux.h_fan, by decide, by decide +kernel⟩
