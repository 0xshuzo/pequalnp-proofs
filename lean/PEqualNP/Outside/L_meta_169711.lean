import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169711_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_169711_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169711 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9856127786795139072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169711_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169711_aux.witness], by decide, ?_⟩
  decide +kernel
