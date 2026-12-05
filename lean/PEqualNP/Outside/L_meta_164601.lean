import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_164601_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285961073571430528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_164601_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164601_aux.witness], by decide, ?_⟩
  decide +kernel
