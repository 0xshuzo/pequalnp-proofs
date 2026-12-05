import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_143418_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522310862848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143418_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143418_aux.witness], by decide, ?_⟩
  decide +kernel
