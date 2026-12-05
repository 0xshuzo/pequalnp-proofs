import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.and, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149040_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149040 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12649485456322068480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149040_aux.witness, PEqualNP.Outside.L_meta_149040_aux.h_fan, by decide +kernel, by decide +kernel⟩
