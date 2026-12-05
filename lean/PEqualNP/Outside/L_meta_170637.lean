import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170637_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_170637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1121858827263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170637_aux.witness, PEqualNP.Outside.L_meta_170637_aux.h_fan, by decide, by decide +kernel⟩
