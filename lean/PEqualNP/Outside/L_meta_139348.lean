import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139348_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642819665133567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139348_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139348_aux.witness], by decide, ?_⟩
  decide +kernel
