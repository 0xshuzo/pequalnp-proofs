import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152834_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1147872470169948142 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152834_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152834_aux.witness], by decide, ?_⟩
  decide +kernel
