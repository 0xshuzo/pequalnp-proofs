import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166318_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166318_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_166318 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262705969644612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166318_aux.witness, PEqualNP.Outside.L_meta_166318_aux.h_fan, by decide, by decide +kernel⟩
