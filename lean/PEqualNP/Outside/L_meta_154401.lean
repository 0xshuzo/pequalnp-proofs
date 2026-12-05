import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154401_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154401 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209485613306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154401_aux.witness, PEqualNP.Outside.L_meta_154401_aux.h_fan, by decide, by decide +kernel⟩
