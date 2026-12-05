import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153117_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153117 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345516156694579 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153117_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153117_aux.witness], by decide, ?_⟩
  decide +kernel
