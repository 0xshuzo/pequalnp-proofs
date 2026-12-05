import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146725_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_146725_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146725 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654092267648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146725_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146725_aux.witness], by decide, ?_⟩
  decide +kernel
