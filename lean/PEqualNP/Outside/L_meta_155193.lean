import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155193_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21109764264755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155193_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155193_aux.witness], by decide, ?_⟩
  decide +kernel
