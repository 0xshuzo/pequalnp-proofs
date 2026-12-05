import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155875_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [3, 2]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155875_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446729999101722624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155875_aux.witness, PEqualNP.Outside.L_meta_155875_aux.h_fan, by decide +kernel, by decide +kernel⟩
