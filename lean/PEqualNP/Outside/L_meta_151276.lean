import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_151276_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700010870927322624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151276_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151276_aux.witness], by decide, ?_⟩
  decide +kernel
