import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_140095_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212548737869960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140095_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140095_aux.witness], by decide, ?_⟩
  decide +kernel
