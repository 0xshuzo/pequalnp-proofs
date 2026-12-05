import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_140429_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140429 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184914850047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_140429_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140429_aux.witness], by decide, ?_⟩
  decide +kernel
