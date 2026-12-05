import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165312_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [3, 3]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165312_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165312 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014398513760174080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165312_aux.witness, PEqualNP.Outside.L_meta_165312_aux.h_fan, by decide +kernel, by decide +kernel⟩
