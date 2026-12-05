import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148691_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148691_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782710158699286608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148691_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148691_aux.witness], by decide, ?_⟩
  decide +kernel
