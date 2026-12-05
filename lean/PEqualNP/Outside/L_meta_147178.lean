import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147178_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.or, [1, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147178_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914838161815821564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147178_aux.witness, PEqualNP.Outside.L_meta_147178_aux.h_fan, by decide +kernel, by decide +kernel⟩
