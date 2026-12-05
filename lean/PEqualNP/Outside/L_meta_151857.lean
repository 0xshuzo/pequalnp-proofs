import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_151857_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151857 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370590607081471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151857_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151857_aux.witness], by decide, ?_⟩
  decide +kernel
