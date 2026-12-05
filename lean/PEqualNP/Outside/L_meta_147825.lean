import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147825_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_147825_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147825 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375812375283761151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147825_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147825_aux.witness], by decide, ?_⟩
  decide +kernel
