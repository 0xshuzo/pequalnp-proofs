import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154285_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154285_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107615028730595840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154285_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154285_aux.witness], by decide, ?_⟩
  decide +kernel
