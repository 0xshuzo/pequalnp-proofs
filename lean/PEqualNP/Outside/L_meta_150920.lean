import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150920_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150920_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150920 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18326552424675081812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150920_aux.witness, PEqualNP.Outside.L_meta_150920_aux.h_fan, by decide, by decide +kernel⟩
