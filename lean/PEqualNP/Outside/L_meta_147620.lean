import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_147620_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147620 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325602888362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147620_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147620_aux.witness], by decide, ?_⟩
  decide +kernel
