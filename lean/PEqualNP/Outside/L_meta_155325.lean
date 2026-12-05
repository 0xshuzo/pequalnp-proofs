import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155325_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155325_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (554050748544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_155325_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155325_aux.witness], by decide, ?_⟩
  decide +kernel
