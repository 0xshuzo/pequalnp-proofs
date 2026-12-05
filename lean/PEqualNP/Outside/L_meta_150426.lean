import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150426_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150426 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048491092490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150426_aux.witness, PEqualNP.Outside.L_meta_150426_aux.h_fan, by decide, by decide +kernel⟩
