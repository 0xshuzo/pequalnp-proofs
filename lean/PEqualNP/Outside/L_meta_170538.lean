import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [9, 3]⟩,
    ⟨GateOp.or, [10, 5]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170538_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441178624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170538_aux.witness, PEqualNP.Outside.L_meta_170538_aux.h_fan, by decide +kernel, by decide +kernel⟩
