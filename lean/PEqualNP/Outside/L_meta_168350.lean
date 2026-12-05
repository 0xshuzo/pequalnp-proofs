import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.and, [10, 4]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168350_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168350 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (31525197407322112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168350_aux.witness, PEqualNP.Outside.L_meta_168350_aux.h_fan, by decide, by decide +kernel⟩
