import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152642_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894321151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152642_aux.witness, PEqualNP.Outside.L_meta_152642_aux.h_fan, by decide +kernel, by decide +kernel⟩
