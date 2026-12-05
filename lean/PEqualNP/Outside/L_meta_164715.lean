import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164715_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 0]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164715_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164715 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362863835674760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164715_aux.witness, PEqualNP.Outside.L_meta_164715_aux.h_fan, by decide +kernel, by decide +kernel⟩
