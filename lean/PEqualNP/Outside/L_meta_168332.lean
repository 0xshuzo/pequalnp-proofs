import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168332_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_168332_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095233372160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168332_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168332_aux.witness], by decide, ?_⟩
  decide +kernel
