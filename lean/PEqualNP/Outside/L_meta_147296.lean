import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_147296_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148633211964839253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147296_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147296_aux.witness], by decide, ?_⟩
  decide +kernel
