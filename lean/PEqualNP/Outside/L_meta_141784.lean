import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141784_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141784 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579775760255393971 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141784_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141784_aux.witness], by decide, ?_⟩
  decide +kernel
