import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [9, 3]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147034_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_147034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18091517378798156595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147034_aux.witness, PEqualNP.Outside.L_meta_147034_aux.h_fan, by decide, by decide +kernel⟩
