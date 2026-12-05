import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_170648_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032170105766016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170648_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170648_aux.witness], by decide, ?_⟩
  decide +kernel
