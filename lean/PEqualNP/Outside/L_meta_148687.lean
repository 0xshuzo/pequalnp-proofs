import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148687_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_148687_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388642879885263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148687_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148687_aux.witness], by decide, ?_⟩
  decide +kernel
