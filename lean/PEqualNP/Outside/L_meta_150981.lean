import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150981_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.or, [10, 4]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150981_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150981 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638662327181472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150981_aux.witness, PEqualNP.Outside.L_meta_150981_aux.h_fan, by decide +kernel, by decide +kernel⟩
