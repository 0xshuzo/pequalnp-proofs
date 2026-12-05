import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_147144_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189934949183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_147144_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147144_aux.witness], by decide, ?_⟩
  decide +kernel
