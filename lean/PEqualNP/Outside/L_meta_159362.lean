import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159362_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_159362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048588402851840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159362_aux.witness, PEqualNP.Outside.L_meta_159362_aux.h_fan, by decide, by decide +kernel⟩
