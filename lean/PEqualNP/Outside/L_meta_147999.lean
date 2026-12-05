import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_147999_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4042321920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_147999_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147999_aux.witness], by decide, ?_⟩
  decide +kernel
