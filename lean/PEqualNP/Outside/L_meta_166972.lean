import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [10, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_166972_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063260207411159232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166972_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166972_aux.witness], by decide, ?_⟩
  decide +kernel
