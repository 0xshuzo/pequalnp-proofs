import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168367_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [10, 7]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168367_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720892709929088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168367_aux.witness, PEqualNP.Outside.L_meta_168367_aux.h_fan, by decide +kernel, by decide +kernel⟩
