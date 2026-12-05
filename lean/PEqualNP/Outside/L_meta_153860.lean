import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153860_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_153860_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18181031699927793664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_153860_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153860_aux.witness], by decide, ?_⟩
  decide +kernel
