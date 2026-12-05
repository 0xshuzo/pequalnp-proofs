import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_139565_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002855699808000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139565_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139565_aux.witness], by decide, ?_⟩
  decide +kernel
