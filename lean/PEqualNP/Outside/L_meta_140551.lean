import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140551_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148915421380957695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140551_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140551_aux.witness], by decide, ?_⟩
  decide +kernel
