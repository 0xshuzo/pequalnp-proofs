import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [9, 6]⟩,
    ⟨GateOp.and, [1, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158019_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158019 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074056395780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158019_aux.witness, PEqualNP.Outside.L_meta_158019_aux.h_fan, by decide +kernel, by decide +kernel⟩
