import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167459_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167459 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681808127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167459_aux.witness, PEqualNP.Outside.L_meta_167459_aux.h_fan, by decide, by decide +kernel⟩
