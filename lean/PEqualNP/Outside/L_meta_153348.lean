import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [9, 3]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153348_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738109350911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153348_aux.witness, PEqualNP.Outside.L_meta_153348_aux.h_fan, by decide, by decide +kernel⟩
