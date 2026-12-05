import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_146415_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689330041439855136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146415_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146415_aux.witness], by decide, ?_⟩
  decide +kernel
