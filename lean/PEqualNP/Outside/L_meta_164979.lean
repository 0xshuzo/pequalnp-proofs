import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164979_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [9, 3]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [11, 6]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164979_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365864765699601407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164979_aux.witness, PEqualNP.Outside.L_meta_164979_aux.h_fan, by decide +kernel, by decide +kernel⟩
