import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147838_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [1, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147838_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147838 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758242995317755855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147838_aux.witness, PEqualNP.Outside.L_meta_147838_aux.h_fan, by decide +kernel, by decide +kernel⟩
