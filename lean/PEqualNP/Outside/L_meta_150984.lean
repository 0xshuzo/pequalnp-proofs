import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_150984_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743936270598143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_150984_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150984_aux.witness], by decide, ?_⟩
  decide +kernel
