import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [4, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157483_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157483 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388197282831925248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157483_aux.witness, PEqualNP.Outside.L_meta_157483_aux.h_fan, by decide +kernel, by decide +kernel⟩
