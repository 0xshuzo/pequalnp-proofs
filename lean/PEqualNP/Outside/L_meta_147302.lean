import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_147302_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369478617071615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147302_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147302_aux.witness], by decide, ?_⟩
  decide +kernel
