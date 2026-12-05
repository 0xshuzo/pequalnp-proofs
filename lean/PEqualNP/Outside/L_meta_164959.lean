import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164959_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164959 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641734781403136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164959_aux.witness, PEqualNP.Outside.L_meta_164959_aux.h_fan, by decide +kernel, by decide +kernel⟩
