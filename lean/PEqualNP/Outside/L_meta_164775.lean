import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164775_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164775_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164775 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427599085184482235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164775_aux.witness, PEqualNP.Outside.L_meta_164775_aux.h_fan, by decide +kernel, by decide +kernel⟩
