import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.and, [10, 6]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165462_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165462 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472331606839014195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165462_aux.witness, PEqualNP.Outside.L_meta_165462_aux.h_fan, by decide +kernel, by decide +kernel⟩
