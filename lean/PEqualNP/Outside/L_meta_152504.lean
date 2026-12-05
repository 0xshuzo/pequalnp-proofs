import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_152504_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374123533992984576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152504_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152504_aux.witness], by decide, ?_⟩
  decide +kernel
