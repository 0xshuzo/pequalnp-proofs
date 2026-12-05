import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_151298_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151298 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419992912849860085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151298_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151298_aux.witness], by decide, ?_⟩
  decide +kernel
