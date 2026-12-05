import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151538_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374538342771939159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151538_aux.witness, PEqualNP.Outside.L_meta_151538_aux.h_fan, by decide, by decide +kernel⟩
