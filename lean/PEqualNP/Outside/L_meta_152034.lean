import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152034_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992540879279445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152034_aux.witness, PEqualNP.Outside.L_meta_152034_aux.h_fan, by decide, by decide +kernel⟩
