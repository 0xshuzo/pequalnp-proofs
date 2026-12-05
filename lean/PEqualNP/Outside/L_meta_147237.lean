import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [9, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_147237_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084943179730821120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147237_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147237_aux.witness], by decide, ?_⟩
  decide +kernel
