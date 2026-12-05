import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149512_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521772797831654143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149512_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149512_aux.witness], by decide, ?_⟩
  decide +kernel
