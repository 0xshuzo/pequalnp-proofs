import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_166869_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686481819107328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166869_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166869_aux.witness], by decide, ?_⟩
  decide +kernel
