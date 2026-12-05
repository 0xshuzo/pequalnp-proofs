import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151426_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151426 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070278086655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151426_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151426_aux.witness], by decide, ?_⟩
  decide +kernel
