import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170096_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_170096 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463462021202120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170096_aux.witness, PEqualNP.Outside.L_meta_170096_aux.h_fan, by decide, by decide +kernel⟩
