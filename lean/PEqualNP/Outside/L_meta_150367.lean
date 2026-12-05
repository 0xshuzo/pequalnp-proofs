import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150367_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 5]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150367_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880407269928960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150367_aux.witness, PEqualNP.Outside.L_meta_150367_aux.h_fan, by decide +kernel, by decide +kernel⟩
