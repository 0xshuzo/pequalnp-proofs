import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165420_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165420_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165420 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414897920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165420_aux.witness, PEqualNP.Outside.L_meta_165420_aux.h_fan, by decide +kernel, by decide +kernel⟩
