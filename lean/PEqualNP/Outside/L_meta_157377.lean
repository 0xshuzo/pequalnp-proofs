import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157377_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_157377 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123139405148415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157377_aux.witness, PEqualNP.Outside.L_meta_157377_aux.h_fan, by decide, by decide +kernel⟩
