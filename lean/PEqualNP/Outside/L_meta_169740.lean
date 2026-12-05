import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169740_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169740_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169740 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18254493731108748628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169740_aux.witness, PEqualNP.Outside.L_meta_169740_aux.h_fan, by decide +kernel, by decide +kernel⟩
