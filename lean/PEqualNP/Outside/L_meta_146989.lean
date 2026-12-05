import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146989_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_146989_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441957826578284527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_146989_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146989_aux.witness], by decide, ?_⟩
  decide +kernel
