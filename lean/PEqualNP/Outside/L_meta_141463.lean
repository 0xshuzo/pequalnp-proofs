import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_141463_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141463 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492869120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141463_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141463_aux.witness], by decide, ?_⟩
  decide +kernel
