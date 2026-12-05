import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_166417_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150322087595234650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166417_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166417_aux.witness], by decide, ?_⟩
  decide +kernel
