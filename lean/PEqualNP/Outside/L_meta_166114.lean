import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166114_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1663823975814739767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166114_aux.witness, PEqualNP.Outside.L_meta_166114_aux.h_fan, by decide +kernel, by decide +kernel⟩
