import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [7, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_142364_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829339523361440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142364_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142364_aux.witness], by decide, ?_⟩
  decide +kernel
