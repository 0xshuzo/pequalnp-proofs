import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_146260_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57645199916007168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_146260_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146260_aux.witness], by decide, ?_⟩
  decide +kernel
