import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [6, 7]⟩
  ], 8⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143376_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143376 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459981684735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143376_aux.witness, PEqualNP.Outside.L_meta_143376_aux.h_fan, by decide, by decide +kernel⟩
