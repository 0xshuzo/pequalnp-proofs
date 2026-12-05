import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155974_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155974_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_155974 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217515815167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155974_aux.witness, PEqualNP.Outside.L_meta_155974_aux.h_fan, by decide, by decide +kernel⟩
