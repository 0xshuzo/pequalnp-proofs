import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_143394_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386857164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143394_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143394_aux.witness], by decide, ?_⟩
  decide +kernel
