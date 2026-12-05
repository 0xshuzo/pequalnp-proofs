import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_166198_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229501390256083200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166198_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166198_aux.witness], by decide, ?_⟩
  decide +kernel
