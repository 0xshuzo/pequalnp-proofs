import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [4, 4]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [11, 8]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158939_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158939 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446673704965373951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158939_aux.witness, PEqualNP.Outside.L_meta_158939_aux.h_fan, by decide +kernel, by decide +kernel⟩
