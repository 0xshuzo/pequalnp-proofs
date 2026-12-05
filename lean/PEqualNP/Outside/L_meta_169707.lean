import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169707_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169707 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398890398489902421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_169707_aux.witness, PEqualNP.Outside.L_meta_169707_aux.h_fan, by decide, by decide +kernel⟩
