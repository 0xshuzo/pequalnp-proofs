import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147951_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147951_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948693354479288320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147951_aux.witness, PEqualNP.Outside.L_meta_147951_aux.h_fan, by decide +kernel, by decide +kernel⟩
