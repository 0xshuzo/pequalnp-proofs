import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149524_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3996724180559558519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149524_aux.witness, PEqualNP.Outside.L_meta_149524_aux.h_fan, by decide +kernel, by decide +kernel⟩
