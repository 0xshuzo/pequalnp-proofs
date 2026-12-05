import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170120_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996504404865843200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170120_aux.witness, PEqualNP.Outside.L_meta_170120_aux.h_fan, by decide +kernel, by decide +kernel⟩
