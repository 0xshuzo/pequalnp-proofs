import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156810_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156810_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156810 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16842753 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156810_aux.witness, PEqualNP.Outside.L_meta_156810_aux.h_fan, by decide +kernel, by decide +kernel⟩
