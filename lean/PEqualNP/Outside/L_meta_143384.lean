import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_143384_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974187290325090304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143384_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143384_aux.witness], by decide, ?_⟩
  decide +kernel
