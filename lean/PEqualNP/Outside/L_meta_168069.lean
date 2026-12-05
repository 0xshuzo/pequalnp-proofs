import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168069_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907062872761958399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168069_aux.witness, PEqualNP.Outside.L_meta_168069_aux.h_fan, by decide, by decide +kernel⟩
