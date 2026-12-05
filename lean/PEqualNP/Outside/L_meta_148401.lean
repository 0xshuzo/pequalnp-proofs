import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_148401_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565729893056512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_148401_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148401_aux.witness], by decide, ?_⟩
  decide +kernel
