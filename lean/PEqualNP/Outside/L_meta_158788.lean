import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158788_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158788_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_158788 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1440892393330008063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_158788_aux.witness, PEqualNP.Outside.L_meta_158788_aux.h_fan, by decide, by decide +kernel⟩
