import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139780_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_139780_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_139780 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302028406222347741 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_139780_aux.witness, PEqualNP.Outside.L_meta_139780_aux.h_fan, by decide, by decide +kernel⟩
