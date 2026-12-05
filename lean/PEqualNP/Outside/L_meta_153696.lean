import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153696_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153696_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153696 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574252137558835455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153696_aux.witness, PEqualNP.Outside.L_meta_153696_aux.h_fan, by decide, by decide +kernel⟩
