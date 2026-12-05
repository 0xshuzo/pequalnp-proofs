import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143363_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743322090274800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_143363_aux.witness, PEqualNP.Outside.L_meta_143363_aux.h_fan, by decide, by decide +kernel⟩
