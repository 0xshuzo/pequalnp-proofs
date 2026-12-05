import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142546_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_142546_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834898642702095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142546_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142546_aux.witness], by decide, ?_⟩
  decide +kernel
