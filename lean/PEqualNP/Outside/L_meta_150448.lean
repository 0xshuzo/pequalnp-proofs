import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150448_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1104665588531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150448_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150448_aux.witness], by decide, ?_⟩
  decide +kernel
