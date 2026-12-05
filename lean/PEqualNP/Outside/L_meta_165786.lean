import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165786_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942324422652195071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165786_aux.witness, PEqualNP.Outside.L_meta_165786_aux.h_fan, by decide +kernel, by decide +kernel⟩
