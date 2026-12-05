import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146370_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_146370_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (614741349279203328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146370_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146370_aux.witness], by decide, ?_⟩
  decide +kernel
