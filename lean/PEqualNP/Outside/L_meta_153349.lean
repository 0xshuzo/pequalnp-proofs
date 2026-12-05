import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [5, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153349_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423202472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153349_aux.witness, PEqualNP.Outside.L_meta_153349_aux.h_fan, by decide +kernel, by decide +kernel⟩
