import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153199_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153199_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153199 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681752098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153199_aux.witness, PEqualNP.Outside.L_meta_153199_aux.h_fan, by decide, by decide +kernel⟩
