import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151340_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207390836229931212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_151340_aux.witness, PEqualNP.Outside.L_meta_151340_aux.h_fan, by decide, by decide +kernel⟩
