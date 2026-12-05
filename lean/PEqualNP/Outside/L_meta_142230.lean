import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 6]⟩], 8⟩

end PEqualNP.Outside.L_meta_142230_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142230 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308711104238 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142230_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142230_aux.witness], by decide, ?_⟩
  decide +kernel
