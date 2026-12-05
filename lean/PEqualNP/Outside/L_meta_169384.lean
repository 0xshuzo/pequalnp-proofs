import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169384_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707363488133755767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169384_aux.witness, PEqualNP.Outside.L_meta_169384_aux.h_fan, by decide, by decide +kernel⟩
