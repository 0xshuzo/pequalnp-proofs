import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153021_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153021 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770534637974515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153021_aux.witness, PEqualNP.Outside.L_meta_153021_aux.h_fan, by decide, by decide +kernel⟩
