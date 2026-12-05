import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151756_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151756_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1395855709851049823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151756_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151756_aux.witness], by decide, ?_⟩
  decide +kernel
