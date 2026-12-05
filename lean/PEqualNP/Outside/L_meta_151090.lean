import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151090_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151090_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151090 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5796221166434709744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151090_aux.witness, PEqualNP.Outside.L_meta_151090_aux.h_fan, by decide, by decide +kernel⟩
