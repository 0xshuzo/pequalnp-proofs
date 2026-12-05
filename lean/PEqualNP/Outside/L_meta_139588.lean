import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_139588_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709506094217015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139588_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139588_aux.witness], by decide, ?_⟩
  decide +kernel
