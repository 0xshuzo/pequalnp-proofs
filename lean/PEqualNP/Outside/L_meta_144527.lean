import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [7, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_144527_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432369939152957132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144527_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144527_aux.witness], by decide, ?_⟩
  decide +kernel
