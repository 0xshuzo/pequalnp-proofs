import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160627_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_160627_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757245141068562496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160627_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160627_aux.witness], by decide, ?_⟩
  decide +kernel
