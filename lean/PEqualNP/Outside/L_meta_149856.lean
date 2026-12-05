import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149856_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [9, 0]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149856_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_149856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261800035698256554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149856_aux.witness, PEqualNP.Outside.L_meta_149856_aux.h_fan, by decide, by decide +kernel⟩
