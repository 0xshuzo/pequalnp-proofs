import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_145449_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6187195288078079317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145449_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145449_aux.witness], by decide, ?_⟩
  decide +kernel
