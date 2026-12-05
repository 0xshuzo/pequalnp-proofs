import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157811_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157811_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556423725073476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_157811_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157811_aux.witness], by decide, ?_⟩
  decide +kernel
