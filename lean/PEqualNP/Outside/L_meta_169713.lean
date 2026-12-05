import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169713_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [9, 6]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169713_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295108456255389695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169713_aux.witness, PEqualNP.Outside.L_meta_169713_aux.h_fan, by decide +kernel, by decide +kernel⟩
