import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 2]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168390_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (343597383792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168390_aux.witness, PEqualNP.Outside.L_meta_168390_aux.h_fan, by decide +kernel, by decide +kernel⟩
