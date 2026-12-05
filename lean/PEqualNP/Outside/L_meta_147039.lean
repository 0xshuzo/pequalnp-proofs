import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_147039_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829373883056128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147039_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147039_aux.witness], by decide, ?_⟩
  decide +kernel
