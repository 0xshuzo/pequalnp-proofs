import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168266_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168266_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432200836844879872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168266_aux.witness, PEqualNP.Outside.L_meta_168266_aux.h_fan, by decide, by decide +kernel⟩
