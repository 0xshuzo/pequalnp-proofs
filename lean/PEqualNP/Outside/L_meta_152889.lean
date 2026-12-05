import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152889_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_152889_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771524198136217342 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152889_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152889_aux.witness], by decide, ?_⟩
  decide +kernel
