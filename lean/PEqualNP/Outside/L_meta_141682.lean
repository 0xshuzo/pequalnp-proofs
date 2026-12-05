import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_141682_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571340471959500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141682_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141682_aux.witness], by decide, ?_⟩
  decide +kernel
