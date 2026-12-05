import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141907_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [1, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141907_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141907 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411738713132417024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141907_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141907_aux.witness], by decide, ?_⟩
  decide +kernel
