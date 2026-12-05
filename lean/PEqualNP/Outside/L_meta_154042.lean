import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154042_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72620539746975743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154042_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154042_aux.witness], by decide, ?_⟩
  decide +kernel
