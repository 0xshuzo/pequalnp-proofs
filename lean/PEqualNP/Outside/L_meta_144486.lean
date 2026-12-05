import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144486_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_144486_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370169552430956544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144486_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144486_aux.witness], by decide, ?_⟩
  decide +kernel
