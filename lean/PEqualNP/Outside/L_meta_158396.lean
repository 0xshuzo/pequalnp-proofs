import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_158396_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689353229968553783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_158396_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158396_aux.witness], by decide, ?_⟩
  decide +kernel
