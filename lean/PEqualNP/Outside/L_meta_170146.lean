import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170146_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520853841772424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170146_aux.witness, PEqualNP.Outside.L_meta_170146_aux.h_fan, by decide +kernel, by decide +kernel⟩
