import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149491_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588498506040516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149491_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149491_aux.witness], by decide, ?_⟩
  decide +kernel
