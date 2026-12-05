import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_139735_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139735 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446648042535757992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_139735_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139735_aux.witness], by decide, ?_⟩
  decide +kernel
