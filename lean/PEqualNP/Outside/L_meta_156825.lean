import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [3, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156825_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156825 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510259238151188480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156825_aux.witness, PEqualNP.Outside.L_meta_156825_aux.h_fan, by decide +kernel, by decide +kernel⟩
