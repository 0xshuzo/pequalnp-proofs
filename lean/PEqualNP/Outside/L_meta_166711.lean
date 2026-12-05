import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166711_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [11, 0]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166711_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166711 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927604842156452586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166711_aux.witness, PEqualNP.Outside.L_meta_166711_aux.h_fan, by decide +kernel, by decide +kernel⟩
