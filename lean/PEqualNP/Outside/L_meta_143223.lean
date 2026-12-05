import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_143223_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954631557120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_143223_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143223_aux.witness], by decide, ?_⟩
  decide +kernel
