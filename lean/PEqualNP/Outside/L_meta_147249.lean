import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_147249_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147249 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973488400990156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147249_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147249_aux.witness], by decide, ?_⟩
  decide +kernel
