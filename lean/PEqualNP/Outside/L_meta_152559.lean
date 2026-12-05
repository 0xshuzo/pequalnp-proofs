import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_152559_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756194299067009160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152559_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152559_aux.witness], by decide, ?_⟩
  decide +kernel
