import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_146183_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578450067422061090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146183_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146183_aux.witness], by decide, ?_⟩
  decide +kernel
