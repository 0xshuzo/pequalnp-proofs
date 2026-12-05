import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151588_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_151588 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181123705601276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151588_aux.witness, PEqualNP.Outside.L_meta_151588_aux.h_fan, by decide, by decide +kernel⟩
