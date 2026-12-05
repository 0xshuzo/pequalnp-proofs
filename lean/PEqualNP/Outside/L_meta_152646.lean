import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 0]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152646_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2345052144162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152646_aux.witness, PEqualNP.Outside.L_meta_152646_aux.h_fan, by decide, by decide +kernel⟩
