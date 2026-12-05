import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_152386_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93462514955520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152386_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152386_aux.witness], by decide, ?_⟩
  decide +kernel
