import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158579_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_158579 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982979174004599466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158579_aux.witness, PEqualNP.Outside.L_meta_158579_aux.h_fan, by decide, by decide +kernel⟩
