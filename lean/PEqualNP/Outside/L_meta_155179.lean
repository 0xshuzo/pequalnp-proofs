import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155179_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155179_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986953312727273813 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155179_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155179_aux.witness], by decide, ?_⟩
  decide +kernel
