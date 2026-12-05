import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150601_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777209999622382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150601_aux.witness, PEqualNP.Outside.L_meta_150601_aux.h_fan, by decide, by decide +kernel⟩
