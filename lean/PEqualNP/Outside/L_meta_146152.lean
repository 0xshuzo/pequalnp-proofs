import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146152_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_146152_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259361138519179264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_146152_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146152_aux.witness], by decide, ?_⟩
  decide +kernel
