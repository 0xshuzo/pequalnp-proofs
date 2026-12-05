import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152909_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152909 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854665891784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_152909_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152909_aux.witness], by decide, ?_⟩
  decide +kernel
