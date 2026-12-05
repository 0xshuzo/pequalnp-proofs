import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [7, 2]⟩
  ], 8⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143354_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143354 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902824189954408688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143354_aux.witness, PEqualNP.Outside.L_meta_143354_aux.h_fan, by decide, by decide +kernel⟩
