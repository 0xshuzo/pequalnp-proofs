import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167192_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167192 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6510516212833320960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167192_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167192_aux.witness], by decide, ?_⟩
  decide +kernel
