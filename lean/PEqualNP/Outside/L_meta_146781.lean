import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146781_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_146781_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146781 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226067696263364607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146781_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146781_aux.witness], by decide, ?_⟩
  decide +kernel
