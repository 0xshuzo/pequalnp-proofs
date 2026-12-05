import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_153368_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10160275792769091584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_153368_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153368_aux.witness], by decide, ?_⟩
  decide +kernel
