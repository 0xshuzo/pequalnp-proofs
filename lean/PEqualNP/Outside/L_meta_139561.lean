import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [7, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_139561_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259086663321736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139561_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139561_aux.witness], by decide, ?_⟩
  decide +kernel
