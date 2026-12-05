import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.and, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150497_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17222045354539679488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150497_aux.witness, PEqualNP.Outside.L_meta_150497_aux.h_fan, by decide, by decide +kernel⟩
