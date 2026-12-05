import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159006_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [10, 5]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159006_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070829375488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159006_aux.witness, PEqualNP.Outside.L_meta_159006_aux.h_fan, by decide +kernel, by decide +kernel⟩
