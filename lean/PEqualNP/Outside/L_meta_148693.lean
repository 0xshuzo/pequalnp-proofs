import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148693_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_148693_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077646506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148693_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148693_aux.witness], by decide, ?_⟩
  decide +kernel
