import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143365_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520605561651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_143365_aux.witness, PEqualNP.Outside.L_meta_143365_aux.h_fan, by decide, by decide +kernel⟩
