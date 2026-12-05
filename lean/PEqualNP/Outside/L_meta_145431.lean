import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145431_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_145431_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422254655513362176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145431_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145431_aux.witness], by decide, ?_⟩
  decide +kernel
