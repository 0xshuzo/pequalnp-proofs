import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149262_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_149262_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37563783979562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149262_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149262_aux.witness], by decide, ?_⟩
  decide +kernel
