import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147598_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147598 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (81604378643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147598_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147598_aux.witness], by decide, ?_⟩
  decide +kernel
