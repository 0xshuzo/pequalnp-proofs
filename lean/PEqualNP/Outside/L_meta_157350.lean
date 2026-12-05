import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_157350_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038489968880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157350_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157350_aux.witness], by decide, ?_⟩
  decide +kernel
