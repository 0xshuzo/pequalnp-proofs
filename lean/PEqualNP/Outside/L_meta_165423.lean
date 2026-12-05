import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165423_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_165423 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160924287382323199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_165423_aux.witness, PEqualNP.Outside.L_meta_165423_aux.h_fan, by decide, by decide +kernel⟩
