import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_158867_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158672486134185984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158867_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158867_aux.witness], by decide, ?_⟩
  decide +kernel
