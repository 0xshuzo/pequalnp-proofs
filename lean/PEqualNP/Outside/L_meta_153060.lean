import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153060_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_153060_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153060 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529750066854887628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_153060_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153060_aux.witness], by decide, ?_⟩
  decide +kernel
