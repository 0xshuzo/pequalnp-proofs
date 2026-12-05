import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_139537_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294876012871680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139537_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139537_aux.witness], by decide, ?_⟩
  decide +kernel
