import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156646_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_156646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10995116277760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156646_aux.witness, PEqualNP.Outside.L_meta_156646_aux.h_fan, by decide, by decide +kernel⟩
