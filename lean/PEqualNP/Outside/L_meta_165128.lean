import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165128_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165128_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_165128 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316418539331359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_165128_aux.witness, PEqualNP.Outside.L_meta_165128_aux.h_fan, by decide, by decide +kernel⟩
