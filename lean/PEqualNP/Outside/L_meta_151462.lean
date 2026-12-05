import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_151462_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360574947103343872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151462_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151462_aux.witness], by decide, ?_⟩
  decide +kernel
