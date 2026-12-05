import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_156179_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (549755813888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156179_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156179_aux.witness], by decide, ?_⟩
  decide +kernel
