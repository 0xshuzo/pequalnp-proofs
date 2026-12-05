import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_139631_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139631_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139631_aux.witness], by decide, ?_⟩
  decide +kernel
