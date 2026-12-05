import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150223_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692839683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150223_aux.witness, PEqualNP.Outside.L_meta_150223_aux.h_fan, by decide +kernel, by decide +kernel⟩
