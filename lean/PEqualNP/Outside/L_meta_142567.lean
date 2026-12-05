import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_142567_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258968755455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_142567_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142567_aux.witness], by decide, ?_⟩
  decide +kernel
