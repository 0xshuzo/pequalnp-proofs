import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143355_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158484986476320127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143355_aux.witness, PEqualNP.Outside.L_meta_143355_aux.h_fan, by decide, by decide +kernel⟩
