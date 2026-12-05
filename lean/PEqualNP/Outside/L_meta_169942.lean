import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169942_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169942_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169942 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (795733070580809728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169942_aux.witness, PEqualNP.Outside.L_meta_169942_aux.h_fan, by decide, by decide +kernel⟩
