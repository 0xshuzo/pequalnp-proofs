import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161286_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.or, [9, 1]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_161286_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_161286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518516327203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_161286_aux.witness, PEqualNP.Outside.L_meta_161286_aux.h_fan, by decide +kernel, by decide +kernel⟩
