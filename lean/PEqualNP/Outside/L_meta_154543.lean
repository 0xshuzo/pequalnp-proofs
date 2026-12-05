import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_154543_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6727636073935035648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154543_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154543_aux.witness], by decide, ?_⟩
  decide +kernel
