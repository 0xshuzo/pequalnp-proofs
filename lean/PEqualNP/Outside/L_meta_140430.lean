import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_140430_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140430 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178124200500684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_140430_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140430_aux.witness], by decide, ?_⟩
  decide +kernel
