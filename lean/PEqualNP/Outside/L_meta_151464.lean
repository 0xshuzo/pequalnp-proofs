import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_151464_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151464 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723351173086698973 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151464_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151464_aux.witness], by decide, ?_⟩
  decide +kernel
