import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152937_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_152937_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152937 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462740466696224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_152937_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152937_aux.witness], by decide, ?_⟩
  decide +kernel
