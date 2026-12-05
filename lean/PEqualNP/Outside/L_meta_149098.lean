import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_149098_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681808655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149098_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149098_aux.witness], by decide, ?_⟩
  decide +kernel
