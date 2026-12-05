import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_167498_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167498 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492890901 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_167498_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167498_aux.witness], by decide, ?_⟩
  decide +kernel
