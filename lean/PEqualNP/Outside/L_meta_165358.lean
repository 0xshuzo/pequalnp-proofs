import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165358_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_165358 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641545562910972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_165358_aux.witness, PEqualNP.Outside.L_meta_165358_aux.h_fan, by decide, by decide +kernel⟩
