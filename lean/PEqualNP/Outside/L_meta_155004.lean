import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155004_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229858001104360789 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155004_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155004_aux.witness], by decide, ?_⟩
  decide +kernel
