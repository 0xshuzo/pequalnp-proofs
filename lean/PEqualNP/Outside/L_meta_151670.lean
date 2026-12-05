import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151670_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151670_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689293615822209279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151670_aux.witness, PEqualNP.Outside.L_meta_151670_aux.h_fan, by decide, by decide +kernel⟩
