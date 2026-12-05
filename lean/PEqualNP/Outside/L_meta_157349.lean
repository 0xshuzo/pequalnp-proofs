import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157349_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574428019164487925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157349_aux.witness, PEqualNP.Outside.L_meta_157349_aux.h_fan, by decide +kernel, by decide +kernel⟩
