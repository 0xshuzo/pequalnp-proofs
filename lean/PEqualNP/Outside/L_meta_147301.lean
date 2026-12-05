import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147301_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [11]⟩], 14⟩

end PEqualNP.Outside.L_meta_147301_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289450099686528341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_147301_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147301_aux.witness], by decide, ?_⟩
  decide +kernel
