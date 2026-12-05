import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166733_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_166733_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166733 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657617788538863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166733_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166733_aux.witness], by decide, ?_⟩
  decide +kernel
