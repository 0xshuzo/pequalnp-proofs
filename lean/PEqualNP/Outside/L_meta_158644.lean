import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158644_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158644 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789168718665055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158644_aux.witness, PEqualNP.Outside.L_meta_158644_aux.h_fan, by decide +kernel, by decide +kernel⟩
