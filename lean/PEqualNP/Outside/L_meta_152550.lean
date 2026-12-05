import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152550_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152550_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152550 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565420317388046336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152550_aux.witness, PEqualNP.Outside.L_meta_152550_aux.h_fan, by decide +kernel, by decide +kernel⟩
