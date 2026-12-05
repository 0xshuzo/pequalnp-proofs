import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153940_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153940_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153940 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446689987186330122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153940_aux.witness, PEqualNP.Outside.L_meta_153940_aux.h_fan, by decide, by decide +kernel⟩
