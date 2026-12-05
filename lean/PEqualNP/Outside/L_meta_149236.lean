import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [9, 6]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149236_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377512271782871040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149236_aux.witness, PEqualNP.Outside.L_meta_149236_aux.h_fan, by decide +kernel, by decide +kernel⟩
