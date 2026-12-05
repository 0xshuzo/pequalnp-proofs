import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_171223_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_171223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360329937237376000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171223_aux.witness, PEqualNP.Outside.L_meta_171223_aux.h_fan, by decide, by decide +kernel⟩
