import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152593_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693495040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152593_aux.witness, PEqualNP.Outside.L_meta_152593_aux.h_fan, by decide, by decide +kernel⟩
