import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168835_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085101488764553738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168835_aux.witness, PEqualNP.Outside.L_meta_168835_aux.h_fan, by decide +kernel, by decide +kernel⟩
