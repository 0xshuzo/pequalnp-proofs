import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149814_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149814_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400836737007616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149814_aux.witness, PEqualNP.Outside.L_meta_149814_aux.h_fan, by decide +kernel, by decide +kernel⟩
