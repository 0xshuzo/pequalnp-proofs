import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158261_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_158261_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158261 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565880202428194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_158261_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158261_aux.witness], by decide, ?_⟩
  decide +kernel
