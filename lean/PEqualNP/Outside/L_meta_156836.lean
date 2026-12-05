import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [3, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156836_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880405374074624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156836_aux.witness, PEqualNP.Outside.L_meta_156836_aux.h_fan, by decide +kernel, by decide +kernel⟩
