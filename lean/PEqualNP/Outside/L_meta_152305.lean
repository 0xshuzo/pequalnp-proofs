import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_152305_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069415632847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152305_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152305_aux.witness], by decide, ?_⟩
  decide +kernel
