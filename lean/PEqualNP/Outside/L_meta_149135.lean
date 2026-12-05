import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149135_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149135_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149135 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859129749333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149135_aux.witness, PEqualNP.Outside.L_meta_149135_aux.h_fan, by decide +kernel, by decide +kernel⟩
