import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141427_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141427 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010054943407872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141427_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141427_aux.witness], by decide, ?_⟩
  decide +kernel
