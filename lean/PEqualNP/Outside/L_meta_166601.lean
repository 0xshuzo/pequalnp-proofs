import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166601_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838676381184557056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166601_aux.witness, PEqualNP.Outside.L_meta_166601_aux.h_fan, by decide +kernel, by decide +kernel⟩
