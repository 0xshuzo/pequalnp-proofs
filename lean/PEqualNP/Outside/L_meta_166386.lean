import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166386_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431673852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_166386_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166386_aux.witness], by decide, ?_⟩
  decide +kernel
