import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165913_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165913 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895637329936383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165913_aux.witness, PEqualNP.Outside.L_meta_165913_aux.h_fan, by decide +kernel, by decide +kernel⟩
