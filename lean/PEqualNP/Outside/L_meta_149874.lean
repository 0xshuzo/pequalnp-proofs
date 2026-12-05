import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149874_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603483230928826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149874_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149874_aux.witness], by decide, ?_⟩
  decide +kernel
