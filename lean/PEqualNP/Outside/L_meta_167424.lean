import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167424_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167424 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524614457819398144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167424_aux.witness, PEqualNP.Outside.L_meta_167424_aux.h_fan, by decide, by decide +kernel⟩
