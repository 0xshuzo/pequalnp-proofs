import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147280_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147280 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293875349687431168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147280_aux.witness, PEqualNP.Outside.L_meta_147280_aux.h_fan, by decide +kernel, by decide +kernel⟩
