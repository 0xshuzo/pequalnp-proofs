import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167802_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785143324672016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167802_aux.witness, PEqualNP.Outside.L_meta_167802_aux.h_fan, by decide, by decide +kernel⟩
