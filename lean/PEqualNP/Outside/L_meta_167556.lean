import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167556_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167556_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167556 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519189221898103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167556_aux.witness, PEqualNP.Outside.L_meta_167556_aux.h_fan, by decide, by decide +kernel⟩
