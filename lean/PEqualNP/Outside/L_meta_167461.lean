import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.and, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167461_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167461 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313181676879936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167461_aux.witness, PEqualNP.Outside.L_meta_167461_aux.h_fan, by decide +kernel, by decide +kernel⟩
