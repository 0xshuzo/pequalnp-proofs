import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153335_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153335_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153335 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415775056478015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153335_aux.witness, PEqualNP.Outside.L_meta_153335_aux.h_fan, by decide, by decide +kernel⟩
