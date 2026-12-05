import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153453_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742952723082922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153453_aux.witness, PEqualNP.Outside.L_meta_153453_aux.h_fan, by decide +kernel, by decide +kernel⟩
