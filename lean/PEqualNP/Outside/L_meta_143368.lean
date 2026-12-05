import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [6, 7]⟩
  ], 8⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143368_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814691381296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143368_aux.witness, PEqualNP.Outside.L_meta_143368_aux.h_fan, by decide, by decide +kernel⟩
