import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150403_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150403_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706209229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150403_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150403_aux.witness], by decide, ?_⟩
  decide +kernel
