import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146744_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_146744_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524632048931749888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146744_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146744_aux.witness], by decide, ?_⟩
  decide +kernel
