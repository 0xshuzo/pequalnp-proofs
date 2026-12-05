import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155089_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155089 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706191769 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_155089_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155089_aux.witness], by decide, ?_⟩
  decide +kernel
