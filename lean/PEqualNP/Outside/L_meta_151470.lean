import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_151470_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216084714745006216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151470_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151470_aux.witness], by decide, ?_⟩
  decide +kernel
