import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_142244_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681787050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142244_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142244_aux.witness], by decide, ?_⟩
  decide +kernel
