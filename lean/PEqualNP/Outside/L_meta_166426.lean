import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166426_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_166426 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3314699904051326464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166426_aux.witness, PEqualNP.Outside.L_meta_166426_aux.h_fan, by decide, by decide +kernel⟩
