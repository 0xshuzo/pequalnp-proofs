import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_164628_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937300225884160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164628_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164628_aux.witness], by decide, ?_⟩
  decide +kernel
