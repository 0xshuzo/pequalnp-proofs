import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146997_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_146997_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444177313518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146997_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146997_aux.witness], by decide, ?_⟩
  decide +kernel
