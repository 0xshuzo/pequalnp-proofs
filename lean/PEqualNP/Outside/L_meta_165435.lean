import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165435_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_165435 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524617979477832499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165435_aux.witness, PEqualNP.Outside.L_meta_165435_aux.h_fan, by decide, by decide +kernel⟩
