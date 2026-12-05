import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148921_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_148921_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151635620306288640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148921_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148921_aux.witness], by decide, ?_⟩
  decide +kernel
