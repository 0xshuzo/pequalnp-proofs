import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142391_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897164104703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142391_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142391_aux.witness], by decide, ?_⟩
  decide +kernel
