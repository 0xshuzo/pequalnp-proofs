import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150815_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150815 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442859704371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150815_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150815_aux.witness], by decide, ?_⟩
  decide +kernel
