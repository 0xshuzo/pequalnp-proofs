import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167456_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_167456_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017555811139584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167456_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167456_aux.witness], by decide, ?_⟩
  decide +kernel
