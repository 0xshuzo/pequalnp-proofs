import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153187_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_153187_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446475844614094848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153187_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153187_aux.witness], by decide, ?_⟩
  decide +kernel
