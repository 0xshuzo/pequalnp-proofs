import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165237_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (112588272723558 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165237_aux.witness, PEqualNP.Outside.L_meta_165237_aux.h_fan, by decide +kernel, by decide +kernel⟩
