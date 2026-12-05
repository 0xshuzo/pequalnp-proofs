import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168288_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168288 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476200849646 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168288_aux.witness, PEqualNP.Outside.L_meta_168288_aux.h_fan, by decide, by decide +kernel⟩
