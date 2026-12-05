import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_150263_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598733496320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150263_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150263_aux.witness], by decide, ?_⟩
  decide +kernel
