import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154096_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154096 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374401487099854028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154096_aux.witness, PEqualNP.Outside.L_meta_154096_aux.h_fan, by decide, by decide +kernel⟩
