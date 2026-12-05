import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_151138_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735243122046967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151138_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151138_aux.witness], by decide, ?_⟩
  decide +kernel
