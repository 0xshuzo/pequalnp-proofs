import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149303_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149303_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521881198408499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149303_aux.witness, PEqualNP.Outside.L_meta_149303_aux.h_fan, by decide +kernel, by decide +kernel⟩
