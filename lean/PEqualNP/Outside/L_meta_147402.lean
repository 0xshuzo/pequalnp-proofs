import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147402_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_147402_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187078324097060623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147402_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147402_aux.witness], by decide, ?_⟩
  decide +kernel
