import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153101_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153101_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072283138794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153101_aux.witness, PEqualNP.Outside.L_meta_153101_aux.h_fan, by decide +kernel, by decide +kernel⟩
