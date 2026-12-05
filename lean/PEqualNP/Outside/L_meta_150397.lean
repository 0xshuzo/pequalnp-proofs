import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.and, [8, 3]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150397_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961361605160960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150397_aux.witness, PEqualNP.Outside.L_meta_150397_aux.h_fan, by decide, by decide +kernel⟩
