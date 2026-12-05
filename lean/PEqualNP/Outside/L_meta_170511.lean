import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170511_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374593021166463743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170511_aux.witness, PEqualNP.Outside.L_meta_170511_aux.h_fan, by decide +kernel, by decide +kernel⟩
