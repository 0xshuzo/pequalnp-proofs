import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_147637_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867144787763199948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147637_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147637_aux.witness], by decide, ?_⟩
  decide +kernel
