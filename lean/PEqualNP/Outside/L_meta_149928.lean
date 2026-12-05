import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149928_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148910271715168592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149928_aux.witness, PEqualNP.Outside.L_meta_149928_aux.h_fan, by decide +kernel, by decide +kernel⟩
