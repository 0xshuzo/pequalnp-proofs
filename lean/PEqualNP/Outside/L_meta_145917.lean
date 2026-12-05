import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145917_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_145917_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145917 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5592405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145917_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145917_aux.witness], by decide, ?_⟩
  decide +kernel
