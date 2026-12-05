import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170095_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170095_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170095_aux.witness], by decide, ?_⟩
  decide +kernel
