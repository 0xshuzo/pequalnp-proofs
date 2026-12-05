import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 1]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164854_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16325797761122362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164854_aux.witness, PEqualNP.Outside.L_meta_164854_aux.h_fan, by decide +kernel, by decide +kernel⟩
