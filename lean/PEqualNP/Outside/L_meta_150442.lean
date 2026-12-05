import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_150442_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777149870141680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150442_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150442_aux.witness], by decide, ?_⟩
  decide +kernel
