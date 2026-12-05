import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159573_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159573_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_159573 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723399520733890568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159573_aux.witness, PEqualNP.Outside.L_meta_159573_aux.h_fan, by decide, by decide +kernel⟩
