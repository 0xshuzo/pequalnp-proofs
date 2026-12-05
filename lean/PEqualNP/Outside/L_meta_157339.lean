import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157339_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157339_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157339 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693822815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157339_aux.witness, PEqualNP.Outside.L_meta_157339_aux.h_fan, by decide +kernel, by decide +kernel⟩
