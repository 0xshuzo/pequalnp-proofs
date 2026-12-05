import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157805_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157805_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_157805 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450558539798815234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157805_aux.witness, PEqualNP.Outside.L_meta_157805_aux.h_fan, by decide, by decide +kernel⟩
