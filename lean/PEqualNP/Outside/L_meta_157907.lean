import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157907_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157907_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157907 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (34210314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157907_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157907_aux.witness], by decide, ?_⟩
  decide +kernel
