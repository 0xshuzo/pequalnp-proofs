import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_150605_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150605 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757430443876609228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150605_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150605_aux.witness], by decide, ?_⟩
  decide +kernel
