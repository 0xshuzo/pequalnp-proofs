import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150849_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_150849_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119077601280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150849_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150849_aux.witness], by decide, ?_⟩
  decide +kernel
