import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169786_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427516653314048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169786_aux.witness, PEqualNP.Outside.L_meta_169786_aux.h_fan, by decide +kernel, by decide +kernel⟩
