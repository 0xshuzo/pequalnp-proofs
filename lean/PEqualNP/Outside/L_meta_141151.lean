import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141151_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141151 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392981532806545216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141151_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141151_aux.witness], by decide, ?_⟩
  decide +kernel
