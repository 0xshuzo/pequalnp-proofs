import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_146379_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374948167717224448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146379_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146379_aux.witness], by decide, ?_⟩
  decide +kernel
