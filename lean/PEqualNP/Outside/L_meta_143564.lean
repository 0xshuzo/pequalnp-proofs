import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩,
    ⟨.and, [1, 6]⟩], 7⟩

end PEqualNP.Outside.L_meta_143564_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257822316680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_143564_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143564_aux.witness], by decide, ?_⟩
  decide +kernel
