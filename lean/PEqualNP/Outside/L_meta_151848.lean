import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151848_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081092385901694924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151848_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151848_aux.witness], by decide, ?_⟩
  decide +kernel
