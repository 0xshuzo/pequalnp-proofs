import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_166544_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462600165130240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166544_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166544_aux.witness], by decide, ?_⟩
  decide +kernel
