import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147664_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147664_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710741239394415487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147664_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147664_aux.witness], by decide, ?_⟩
  decide +kernel
