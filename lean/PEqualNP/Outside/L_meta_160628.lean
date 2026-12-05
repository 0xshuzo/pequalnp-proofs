import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_160628_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640069095150 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160628_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160628_aux.witness], by decide, ?_⟩
  decide +kernel
