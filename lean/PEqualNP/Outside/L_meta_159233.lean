import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159233_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_159233_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159233 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003542898900972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159233_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159233_aux.witness], by decide, ?_⟩
  decide +kernel
