import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153220_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 4]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 0]⟩,
    ⟨GateOp.and, [2, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153220_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427997694894320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153220_aux.witness, PEqualNP.Outside.L_meta_153220_aux.h_fan, by decide +kernel, by decide +kernel⟩
