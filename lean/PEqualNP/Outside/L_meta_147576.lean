import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_147576_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147576 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2013231103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_147576_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147576_aux.witness], by decide, ?_⟩
  decide +kernel
