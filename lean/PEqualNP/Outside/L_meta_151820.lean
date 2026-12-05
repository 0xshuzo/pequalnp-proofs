import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151820_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834987683316711423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151820_aux.witness, PEqualNP.Outside.L_meta_151820_aux.h_fan, by decide, by decide +kernel⟩
