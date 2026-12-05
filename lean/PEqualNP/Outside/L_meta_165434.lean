import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165434_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (188750927758083 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165434_aux.witness, PEqualNP.Outside.L_meta_165434_aux.h_fan, by decide +kernel, by decide +kernel⟩
