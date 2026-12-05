import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149184_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_149184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913588121840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_149184_aux.witness, PEqualNP.Outside.L_meta_149184_aux.h_fan, by decide, by decide +kernel⟩
