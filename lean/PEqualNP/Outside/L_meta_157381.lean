import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_157381_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884634382328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157381_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157381_aux.witness], by decide, ?_⟩
  decide +kernel
