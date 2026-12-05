import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150621_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150621 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520852982451200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150621_aux.witness, PEqualNP.Outside.L_meta_150621_aux.h_fan, by decide +kernel, by decide +kernel⟩
