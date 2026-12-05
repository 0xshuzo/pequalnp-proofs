import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166494_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_166494_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954902128230400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166494_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166494_aux.witness], by decide, ?_⟩
  decide +kernel
