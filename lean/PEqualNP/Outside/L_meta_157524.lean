import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [9, 1]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157524_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866615094476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157524_aux.witness, PEqualNP.Outside.L_meta_157524_aux.h_fan, by decide +kernel, by decide +kernel⟩
