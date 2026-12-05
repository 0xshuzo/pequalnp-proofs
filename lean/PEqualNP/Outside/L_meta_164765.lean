import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164765_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.or, [10, 2]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164765_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164765 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578675245281247231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164765_aux.witness, PEqualNP.Outside.L_meta_164765_aux.h_fan, by decide +kernel, by decide +kernel⟩
