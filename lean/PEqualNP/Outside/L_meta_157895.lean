import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157895_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157895 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444773748872577023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_157895_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157895_aux.witness], by decide, ?_⟩
  decide +kernel
