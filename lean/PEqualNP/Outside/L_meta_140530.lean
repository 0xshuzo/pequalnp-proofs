import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140530_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814742696767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140530_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140530_aux.witness], by decide, ?_⟩
  decide +kernel
