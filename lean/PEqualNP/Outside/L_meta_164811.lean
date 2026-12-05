import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164811_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164811_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098613598218040115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164811_aux.witness, PEqualNP.Outside.L_meta_164811_aux.h_fan, by decide +kernel, by decide +kernel⟩
