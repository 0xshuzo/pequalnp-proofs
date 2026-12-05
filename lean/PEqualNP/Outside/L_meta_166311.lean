import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166311_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166311_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166311 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264916277719280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166311_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166311_aux.witness], by decide, ?_⟩
  decide +kernel
