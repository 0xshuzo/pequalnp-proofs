import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_142587_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748490155775232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_142587_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142587_aux.witness], by decide, ?_⟩
  decide +kernel
