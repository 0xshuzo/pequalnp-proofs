import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_146625_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616953451304583168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146625_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146625_aux.witness], by decide, ?_⟩
  decide +kernel
