import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159196_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [10, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_159196_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578431304074207778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159196_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159196_aux.witness], by decide, ?_⟩
  decide +kernel
