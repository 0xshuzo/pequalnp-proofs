import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158662_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158662_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158662 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149477649779873111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158662_aux.witness, PEqualNP.Outside.L_meta_158662_aux.h_fan, by decide +kernel, by decide +kernel⟩
