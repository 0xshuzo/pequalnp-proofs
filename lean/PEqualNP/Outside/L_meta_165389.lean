import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [5, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165389_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165389 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432351243163664384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165389_aux.witness, PEqualNP.Outside.L_meta_165389_aux.h_fan, by decide +kernel, by decide +kernel⟩
