import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150522_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4292739037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150522_aux.witness, PEqualNP.Outside.L_meta_150522_aux.h_fan, by decide, by decide +kernel⟩
