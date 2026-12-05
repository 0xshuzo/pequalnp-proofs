import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_146583_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070256735027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146583_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146583_aux.witness], by decide, ?_⟩
  decide +kernel
