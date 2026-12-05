import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_141909_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014589722044576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141909_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141909_aux.witness], by decide, ?_⟩
  decide +kernel
