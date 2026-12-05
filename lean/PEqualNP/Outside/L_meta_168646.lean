import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168646_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414645920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168646_aux.witness, PEqualNP.Outside.L_meta_168646_aux.h_fan, by decide, by decide +kernel⟩
