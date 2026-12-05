import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155982_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155982_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45212608023797920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155982_aux.witness, PEqualNP.Outside.L_meta_155982_aux.h_fan, by decide +kernel, by decide +kernel⟩
