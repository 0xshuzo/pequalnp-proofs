import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [10, 7]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153579_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153579 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280789781114092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153579_aux.witness, PEqualNP.Outside.L_meta_153579_aux.h_fan, by decide +kernel, by decide +kernel⟩
