import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩], 8⟩

end PEqualNP.Outside.L_meta_141113_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755121997316095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141113_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141113_aux.witness], by decide, ?_⟩
  decide +kernel
