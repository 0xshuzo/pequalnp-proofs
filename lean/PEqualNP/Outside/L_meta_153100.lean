import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [8, 0]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153100_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11141375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153100_aux.witness, PEqualNP.Outside.L_meta_153100_aux.h_fan, by decide, by decide +kernel⟩
