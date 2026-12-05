import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156716_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156716_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156716 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16208631671735492768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156716_aux.witness, PEqualNP.Outside.L_meta_156716_aux.h_fan, by decide +kernel, by decide +kernel⟩
