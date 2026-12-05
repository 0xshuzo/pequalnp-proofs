import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 7]⟩], 8⟩

end PEqualNP.Outside.L_meta_143265_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143265 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723336826295808240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_143265_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143265_aux.witness], by decide, ?_⟩
  decide +kernel
