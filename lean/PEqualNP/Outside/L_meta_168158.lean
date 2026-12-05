import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_168158_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741866096297221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168158_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168158_aux.witness], by decide, ?_⟩
  decide +kernel
