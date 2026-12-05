import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_150470_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524406870024074035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150470_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150470_aux.witness], by decide, ?_⟩
  decide +kernel
