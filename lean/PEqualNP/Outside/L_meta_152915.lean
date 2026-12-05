import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152915_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152915_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152915 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289431336052343876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_152915_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152915_aux.witness], by decide, ?_⟩
  decide +kernel
