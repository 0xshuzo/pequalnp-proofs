import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154958_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_154958_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735356284928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154958_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154958_aux.witness], by decide, ?_⟩
  decide +kernel
