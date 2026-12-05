import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [9, 1]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158959_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_158959 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468072096904822976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_158959_aux.witness, PEqualNP.Outside.L_meta_158959_aux.h_fan, by decide, by decide +kernel⟩
