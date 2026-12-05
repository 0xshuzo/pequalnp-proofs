import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [8, 3]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143406_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143406 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374892092624255744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143406_aux.witness, PEqualNP.Outside.L_meta_143406_aux.h_fan, by decide, by decide +kernel⟩
