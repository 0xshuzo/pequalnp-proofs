import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146741_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146741_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146741 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248961058150101879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146741_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146741_aux.witness], by decide, ?_⟩
  decide +kernel
