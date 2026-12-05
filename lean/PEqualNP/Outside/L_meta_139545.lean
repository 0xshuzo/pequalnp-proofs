import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_139545_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189075169280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139545_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139545_aux.witness], by decide, ?_⟩
  decide +kernel
