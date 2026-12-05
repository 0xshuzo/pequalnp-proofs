import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144501_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_144501_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144501 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744050803059370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_144501_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144501_aux.witness], by decide, ?_⟩
  decide +kernel
