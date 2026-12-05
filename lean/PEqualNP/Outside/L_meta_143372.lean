import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143372_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (290787669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143372_aux.witness, PEqualNP.Outside.L_meta_143372_aux.h_fan, by decide, by decide +kernel⟩
