import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167293_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167293_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167293 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437808112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167293_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167293_aux.witness], by decide, ?_⟩
  decide +kernel
