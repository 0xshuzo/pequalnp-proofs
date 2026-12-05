import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_146294_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146294 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18414092478187306891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146294_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146294_aux.witness], by decide, ?_⟩
  decide +kernel
