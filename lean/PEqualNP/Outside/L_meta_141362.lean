import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_141362_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389309104711742259 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_141362_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141362_aux.witness], by decide, ?_⟩
  decide +kernel
