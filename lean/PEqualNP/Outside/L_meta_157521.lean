import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_157521_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157521 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107615758875036330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157521_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157521_aux.witness], by decide, ?_⟩
  decide +kernel
