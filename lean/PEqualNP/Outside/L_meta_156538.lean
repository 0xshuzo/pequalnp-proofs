import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [2, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156538_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481391042815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156538_aux.witness, PEqualNP.Outside.L_meta_156538_aux.h_fan, by decide +kernel, by decide +kernel⟩
