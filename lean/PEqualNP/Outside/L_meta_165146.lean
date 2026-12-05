import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_165146_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428729679486648320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_165146_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165146_aux.witness], by decide, ?_⟩
  decide +kernel
