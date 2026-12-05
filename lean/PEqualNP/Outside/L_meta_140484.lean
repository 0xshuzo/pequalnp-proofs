import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [7]⟩], 9⟩

end PEqualNP.Outside.L_meta_140484_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872493028672536575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140484_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140484_aux.witness], by decide, ?_⟩
  decide +kernel
