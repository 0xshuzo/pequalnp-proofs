import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_145635_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148948735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145635_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145635_aux.witness], by decide, ?_⟩
  decide +kernel
