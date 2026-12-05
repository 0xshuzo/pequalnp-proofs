import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_160034_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294589491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160034_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160034_aux.witness], by decide, ?_⟩
  decide +kernel
