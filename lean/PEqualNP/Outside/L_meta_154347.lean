import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154347_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139359328828653567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154347_aux.witness, PEqualNP.Outside.L_meta_154347_aux.h_fan, by decide, by decide +kernel⟩
