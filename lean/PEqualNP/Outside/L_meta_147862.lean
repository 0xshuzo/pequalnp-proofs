import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147862_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [3, 2]⟩,
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147862_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147862 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835198792770519040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147862_aux.witness, PEqualNP.Outside.L_meta_147862_aux.h_fan, by decide +kernel, by decide +kernel⟩
