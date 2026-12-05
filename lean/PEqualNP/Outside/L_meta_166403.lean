import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166403_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166403 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376566208143520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_166403_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166403_aux.witness], by decide, ?_⟩
  decide +kernel
