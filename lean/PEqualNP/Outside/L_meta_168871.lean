import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168871_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168871_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168871 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379896054033 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168871_aux.witness, PEqualNP.Outside.L_meta_168871_aux.h_fan, by decide, by decide +kernel⟩
