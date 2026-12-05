import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154637_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610490608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154637_aux.witness, PEqualNP.Outside.L_meta_154637_aux.h_fan, by decide, by decide +kernel⟩
