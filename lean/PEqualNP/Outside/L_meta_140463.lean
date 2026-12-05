import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140463_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925729470898015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140463_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140463_aux.witness], by decide, ?_⟩
  decide +kernel
