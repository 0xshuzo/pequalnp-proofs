import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169747_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.or, [10, 1]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169747_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169747 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974134299018657791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169747_aux.witness, PEqualNP.Outside.L_meta_169747_aux.h_fan, by decide +kernel, by decide +kernel⟩
