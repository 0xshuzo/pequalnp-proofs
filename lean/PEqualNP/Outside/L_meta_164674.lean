import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164674_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164674_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164674 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600190706870959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164674_aux.witness, PEqualNP.Outside.L_meta_164674_aux.h_fan, by decide +kernel, by decide +kernel⟩
