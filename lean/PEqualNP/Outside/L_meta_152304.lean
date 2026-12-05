import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152304_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152304 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17505756669247811824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152304_aux.witness, PEqualNP.Outside.L_meta_152304_aux.h_fan, by decide +kernel, by decide +kernel⟩
