import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147165_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147165 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755044687904768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147165_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147165_aux.witness], by decide, ?_⟩
  decide +kernel
